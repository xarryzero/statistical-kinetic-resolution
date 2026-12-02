"""Audit all 18 historical output digests and replay the three round-three benchmarks.

Run from any directory with a normal Python 3 interpreter. With --source-dir CACHE,
also regenerate the first two replay logs in temporary storage using the installed
packages from requirements.txt. The default audits the saved independent runs.
"""
from __future__ import annotations

import argparse
import hashlib
import json
import math
import os
from pathlib import Path
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
ABS_TOL = 5e-15
REL_TOL = 5e-14
FIRST = {
    "applications/optics_hypergeom_results.json", "applications/optics_joint_results.json",
    "applications/optics_results.json", "applications/synthetic/synthetic_design.csv",
    "applications/synthetic/synthetic_distances.csv", "applications/synthetic/synthetic_power.csv",
    "computations/contact_realization_results.json", "computations/correlated_cubic_results.json",
    "computations/high_order_results.json", "reviews/check_statistics.json", "transition.pdf",
}
SECOND = {
    "r2_ray_geometry_results.json", "r2_finite_threshold_results.json", "r2_fixed_results.json",
    "r2_kernel_results.json", "r2_kernel_metric_results.json", "r2_condition_results.json",
    "../r2-budget-figure.pdf",
}
STIELTJES_DISPLAY = {"normalized", "signed", "error", "certified_bound", "utilization"}


def require(condition, message):
    if not condition:
        raise ValueError(message)


def read(path):
    return json.loads(path.read_text(encoding="utf-8-sig"))


def run(args):
    env = {**os.environ, "PYTHONUTF8": "1", "PYTHONDONTWRITEBYTECODE": "1"}
    proc = subprocess.run([sys.executable, "-B", *map(str, args)], cwd=ROOT, env=env,
                          capture_output=True, encoding="utf-8")
    if proc.returncode:
        raise RuntimeError(proc.stderr or proc.stdout)
    return proc.stdout


def historical(round1, round2):
    reports = []
    for which, data, rows, name, hashkey, expected in [
        (1, round1, "outputs", "file", "replay_sha256", FIRST),
        (2, round2, "runs", "result", "sha256", SECOND),
    ]:
        items = data[rows]
        require(len(items) == len(expected) and {row[name] for row in items} == expected,
                f"Round {which} is missing or duplicating expected outputs")
        for row in items:
            path = (ROOT if which == 1 else ROOT / "computations") / row[name]
            require(row["same_bytes"] is True, f"Recorded output mismatch: {row[name]}")
            expected_hash=(hashlib.sha256(path.read_bytes()).hexdigest() if path.is_file()
                           else read(ROOT/"applications/optical-output-digests.json")[row[name]])
            require(expected_hash == row[hashkey],
                    f"Digest mismatch: {row[name]}")
            if which == 1 and path.suffix != ".pdf":
                require(row["same_text"] is True, f"Recorded text mismatch: {row[name]}")
            if which == 2:
                require(row["checks"] == "passed", f"Failed computation: {row[name]}")
        reports.append(len(items))
    require(all(row["returncode"] == 0 for row in round1["runs"]), "Failed first-round process")
    return reports


def display_path(path):
    return ((len(path) == 3 and path[:2] == ("joint", "smallest_scale_squared_envelope")
             and isinstance(path[2], int))
            or (len(path) == 4 and path[:2] == ("joint", "cells") and isinstance(path[2], int)
                and path[3] in {"squared_lower_over_limit", "squared_upper_over_limit"})
            or (len(path) == 3 and path[0] == "stieltjes"
                and path[1] in {"largest_absolute_error", "largest_certified_fraction"}
                and path[2] in STIELTJES_DISPLAY))


def compare(reference, actual, path, stats):
    if display_path(path):
        require(type(reference) is float and type(actual) is float, f"Wrong display type at {path}")
        require(math.isfinite(reference) and math.isfinite(actual), f"Nonfinite display at {path}")
        delta = abs(actual - reference)
        require(delta <= ABS_TOL + REL_TOL * abs(reference), f"Diagnostic exceeds tolerance at {path}")
        stats["display_fields"] += 1
        stats["max_display_abs_error"] = max(stats["max_display_abs_error"], delta)
        return
    require(type(reference) is type(actual), f"Exact field type differs at {path}")
    if isinstance(reference, dict):
        require(reference.keys() == actual.keys(), f"Object keys differ at {path}")
        for key, value in reference.items():
            compare(value, actual[key], (*path, key), stats)
    elif isinstance(reference, list):
        require(len(reference) == len(actual), f"Array length differs at {path}")
        for i, (left, right) in enumerate(zip(reference, actual)):
            compare(left, right, (*path, i), stats)
    else:
        require(reference == actual, f"Exact value differs at {path}")
        stats["exact_fields"] += 1


def new_stats():
    return {"exact_fields": 0, "display_fields": 0, "max_display_abs_error": 0.0}


def comparator_test():
    display = ("joint", "cells", 0, "squared_upper_over_limit")
    compare(1.0, math.nextafter(1.0, 2.0), display, new_stats())
    for left, right, path in [(1.0, 1.001, display), (1, True, ("joint", "exact_cases")),
                              ("1/9", "2/9", ("cubic", "cases", 0, "weight")),
                              ({"x": 1}, {}, ("any",))]:
        try:
            compare(left, right, path, new_stats())
        except ValueError:
            continue
        raise RuntimeError(f"Comparator accepted a corrupted input at {path}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--source-dir", type=Path, help="Kaye data cache for a fresh three-round run")
    parser.add_argument("--output", type=Path, help="Save the small JSON acceptance report")
    args = parser.parse_args()
    require(__debug__ and not os.environ.get("PYTHONOPTIMIZE"), "Run with Python assertions enabled")
    if not args.source_dir: parser.error("Supply --source-dir for the full replay of the software archive")
    comparator_test()
    with tempfile.TemporaryDirectory() as tmp:
        if args.source_dir:
            first, second = Path(tmp) / "first.json", Path(tmp) / "second.json"
            run(["reproduce.py", "--source-dir", args.source_dir.resolve(), "--log", first])
            run(["reproduce_round2.py", "--log", second])
            source = "newly generated logs"
        else:
            first, second = HERE / "baseline-replay.json", HERE / "round2-replay.json"
            source = "archived independent-run logs"
        one, two = historical(read(first), read(second))
    scripts = ROOT / "computations"
    # Calling run() avoids the joint generator's default file-write entry point.
    call_joint = "import runpy,sys; print(runpy.run_path(sys.argv[1])['run']())"
    outputs = [
        ("joint", "joint-redteam.json", ["-c", call_joint, scripts / "round3_joint_redteam.py"]),
        ("stieltjes", "stieltjes-benchmark.json", [scripts / "round3_stieltjes_bound.py"]),
        ("cubic", "cubic-critical-benchmark.json", [scripts / "round3_cubic_check.py"]),
    ]
    metrics = {}
    for key, target, argv in outputs:
        metrics[key] = new_stats()
        compare(read(HERE / target), json.loads(run(argv)), (key,), metrics[key])
    result = {"status": "passed", "historical_sources": source,
              "first_round_byte_identical": one, "second_round_byte_identical": two,
              "round3_fresh_generators": len(outputs), "round3_diagnostics_abs_tolerance": ABS_TOL,
              "round3_diagnostics_rel_tolerance": REL_TOL, "round3_checks": metrics,
              "maximum_display_abs_error": max(v["max_display_abs_error"] for v in metrics.values()),
              "comparator_regressions": "one tolerated rounding change and four rejected corruptions"}
    message = json.dumps(result, indent=2) + "\n"
    if args.output:
        args.output.write_text(message, encoding="utf-8")
    print(message, end="")


if __name__ == "__main__":
    main()

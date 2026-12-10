"""Rerun checks in a fresh disposable tree; output a small path-independent report."""
import argparse
import hashlib
import importlib.metadata as md
import json
import os
from pathlib import Path
import platform
import shutil
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
def digest(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--report",type=Path)
    args=parser.parse_args()
    report={"python":platform.python_version(),"system":platform.platform(),"packages":{},"runs":[],"comparisons":{}}
    for line in (HERE/"requirements.txt").read_text(encoding="utf8").splitlines():
        pkg,expected=line.split("==")
        report["packages"][pkg]=md.version(pkg)
        if report["packages"][pkg]!=expected:
            raise ValueError("Byte-level replay uses pinned "+pkg+"=="+expected)
    with tempfile.TemporaryDirectory(prefix="journal-figures-numerics-") as name:
        work=Path(name)
        def compare(new,expected):
            rel=new.relative_to(work).as_posix()
            if new.read_bytes()==expected.read_bytes():
                method="identical bytes"
            elif new.suffix==".json" and json.loads(new.read_bytes().decode("utf-8-sig"))==json.loads(expected.read_bytes().decode("utf-8-sig")):
                method="equal JSON values"
            elif new.suffix==".csv" and new.read_text(encoding="utf-8-sig").splitlines()==expected.read_text(encoding="utf-8-sig").splitlines():
                method="equal CSV rows"
            else:
                raise ValueError("Unmatched output "+rel)
            report["comparisons"][rel]={"mode":method,"actual_sha256":digest(new),"archived_sha256":digest(expected)}
        def run(script,*args,output_key=None):
            proc=subprocess.run([sys.executable,"-B",script,*args],cwd=work,env={**os.environ,"PYTHONUTF8":"1","PYTHONDONTWRITEBYTECODE":"1","MPLCONFIGDIR":str(work/"mplconfig")},capture_output=True)
            if proc.returncode: raise RuntimeError(proc.stderr.decode("utf8",errors="replace"))
            val=proc.stdout.decode("utf8").strip()
            record={"script":script,"exit":proc.returncode}
            record["result"]=json.loads(val) if output_key=="json" else val
            report["runs"].append(record)
        for directory in ("v1-figures","covariance-power","checks"):
            if (HERE/directory).is_dir():
                shutil.copytree(HERE/directory,work/directory)
        if (work/"checks").exists():
            run("checks/collision_moment_stress.py","fresh-collision.csv")
            compare(work/"fresh-collision.csv",HERE/"checks/Collision-Moment-Stress.csv")
            run("checks/stieltjes_boundary_check.py",output_key="json")
            run("checks/reader_stieltjes_endpoints.py",output_key="json")
            run("checks/v1-independent-calculations.py","fresh-independent.json",output_key="json")
            compare(work/"fresh-independent.json",HERE/"checks/independent-calculations.json")
        if (work/"v1-figures").exists():
            for script in ("correlated_cubic.py","r2_condition_stress.py","plot_transition.py","r2_plot.py"):
                run("v1-figures/computations/"+script)
            for file in ("computations/correlated_cubic_results.json","computations/r2_condition_results.json","transition.pdf","r2-budget-figure.pdf"):
                compare(work/"v1-figures"/file,HERE/"v1-figures"/file)
            for result,numbered in (("r2-budget-figure.pdf","Fig3-Design-and-Singularity.pdf"),):
                assert digest(work/"v1-figures"/result)==digest(HERE/numbered)
        run("covariance-power/render.py")
        run("covariance-power/check.py")
        for file in ("fixed-designs.csv","covariance-budget.csv","gaussian-power.csv","covariance-power.pdf","covariance-power.svg","covariance-checks.json"):
            compare(work/"covariance-power"/file,HERE/"covariance-power"/file)
        if (HERE/"Fig2-Covariance-and-Power.pdf").exists():
            assert digest(work/"covariance-power/covariance-power.pdf")==digest(HERE/"Fig2-Covariance-and-Power.pdf")
    result=json.dumps(report,indent=2,ensure_ascii=False)+"\n"
    if args.report: args.report.write_text(result,encoding="utf8")
    print(f"Passed {len(report['runs'])} executable checks and {len(report['comparisons'])} output comparisons.")
if __name__=="__main__":
    main()


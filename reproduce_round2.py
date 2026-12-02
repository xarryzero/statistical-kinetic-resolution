"""Replay round-two experiments in a fresh directory with no archived outputs."""
from pathlib import Path
import argparse
import importlib.metadata as meta
import hashlib
import json
import os
import platform
import shutil
import subprocess
import sys
import tempfile

SCRIPTS = [("r2_ray_geometry","r2_ray_geometry_results.json"),
           ("r2_finite_threshold","r2_finite_threshold_results.json"),
           ("r2_fixed_certificates","r2_fixed_results.json"),
           ("r2_kernels","r2_kernel_results.json"),
           ("r2_kernel_metrics","r2_kernel_metric_results.json"),
           ("r2_condition_stress","r2_condition_results.json"),
           ("r2_plot","../r2-budget-figure.pdf")]

def main():
    parser=argparse.ArgumentParser()
    parser.add_argument("--log",type=Path)
    opt=parser.parse_args()
    root=Path(__file__).resolve().parent
    report={"python":platform.python_version(),"system":platform.platform(),
            "packages":{p:meta.version(p) for p in ("numpy","scipy","sympy","matplotlib","reportlab","mpmath")},"runs":[]}
    if not __debug__ or os.environ.get("PYTHONOPTIMIZE"):
        raise RuntimeError("Enable Python assertions to run the verification.")
    with tempfile.TemporaryDirectory() as temp:
        base=Path(temp)/"computations"
        base.mkdir()
        for module,out in SCRIPTS:
            source=module+".py"
            shutil.copyfile(root/"computations"/source,base/source)
            proc=subprocess.run([sys.executable,source],cwd=base,stdout=subprocess.PIPE,
                                stderr=subprocess.STDOUT,encoding="utf-8")
            if proc.returncode:
                raise RuntimeError(proc.stdout)
            a=(base/out).read_bytes()
            b=(root/"computations"/out).read_bytes()
            row={"script":source,"result":out,"checks":"passed","same_bytes":a==b,
                 "sha256":hashlib.sha256(a).hexdigest(),"summary":proc.stdout.splitlines()[:2]}
            report["runs"].append(row)
            print(source,"PASS","identical" if a==b else "representation differs",flush=True)
    if opt.log:
        opt.log.write_text(json.dumps(report,indent=2)+"\n",encoding="utf-8")
if __name__=="__main__":
    main()
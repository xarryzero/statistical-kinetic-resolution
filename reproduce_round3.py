"""Replay third-round exact constructions and compare invariant evidence in fresh processes."""
from pathlib import Path
import argparse, hashlib, json, platform, subprocess, sys
ROOT=Path(__file__).resolve().parent

def run(*args):
    p=subprocess.run([sys.executable,*args],cwd=ROOT,capture_output=True,text=True,encoding="utf-8",check=True)
    return p.stdout

def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--log",type=Path)
    opt=parser.parse_args()
    run("computations/round3_joint_redteam.py","--check")
    out=json.loads(run("computations/round3_stieltjes_bound.py"))
    stored=ROOT/"reviews/round3/stieltjes-benchmark.json"
    expected=json.loads(stored.read_text(encoding="utf-8"))
    assert out==expected
    cubic_path=ROOT/"reviews/round3/cubic-critical-benchmark.json"
    cubic=json.loads(run("computations/round3_cubic_check.py"))
    assert cubic==json.loads(cubic_path.read_text(encoding="utf-8"))
    j=ROOT/"reviews/round3/joint-redteam.json"
    singular=json.loads(j.read_text(encoding="utf-8"))
    evidence={"platform":platform.platform(),"python":platform.python_version(),
              "arithmetic":"fractions.Fraction; binary diagnostics used only for display",
              "critical_cubic_cases":len(cubic["cases"]),"critical_cubic_sha256":digest(cubic_path),
              "joint_cases":singular["exact_cases"],"joint_sha256":digest(j),
              "stieltjes_cases":out["cases"],"stieltjes_physical_threshold":out["physical_sufficient"],
              "stieltjes_sha256":digest(stored),"status":"passed"}
    if opt.log:opt.log.write_text(json.dumps(evidence,indent=2)+"\n",encoding="utf-8")
    print(json.dumps(evidence))
if __name__=="__main__":
    main()

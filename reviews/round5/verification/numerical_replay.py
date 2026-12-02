"""Rerun all three historical rounds, exact/candidate checks and the raw-data analyses.
Pass the two upstream MAT files in --kaye and validationData.xlsx in --nmr.
Use the pinned Python environment specified by requirements.txt. Inputs are never modified.
"""
import argparse
import hashlib
import importlib.metadata as md
import importlib.util
import json
import os
from pathlib import Path
import platform
import subprocess
import sys

HERE=Path(__file__).resolve().parent
ROOT=HERE.parents[2]

def main():
    p=argparse.ArgumentParser(description=__doc__)
    for arg in ("kaye","nmr","evidence"):
        p.add_argument("--"+arg, required=True,type=Path)
    a=p.parse_args()
    out=a.evidence.resolve()
    out.mkdir(parents=True,exist_ok=True)
    def save(name, content):
        (out/name).write_text(content,encoding="utf8")
    def call(name, cmd):
        r=subprocess.run([sys.executable,"-B",*map(str,cmd)],cwd=ROOT,encoding="utf8",
                         stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
        save(name,r.stdout)
        if r.returncode: raise RuntimeError(r.stdout)
        print("PASS",name,flush=True)
    requirements=dict(line.split("==") for line in (ROOT/"requirements.txt").read_text().splitlines() if line.strip())
    versions={pkg:md.version(pkg) for pkg in requirements}
    assert requirements==versions,(requirements,versions)
    inputs={
        a.kaye/"currentIRF.mat":"0714ef383081ee6ce820bb832a1344282a4fcb7ee28d7513f3d78527f946b23d",
        a.kaye/"sampled_decay_counts50to100000_300samples.mat":"1e0388f75840e3be8738728e6b0206aa53922729af4772702799d5388f0f8d25",
        a.nmr:"821c46568fd46f2843276c4785447f9c086e89d3bfeea5ee758f88f48fd8a5db"}
    for path, checksum in inputs.items():
        assert hashlib.sha256(path.read_bytes()).hexdigest()==checksum, path.name
    save("runtime-inputs.json",json.dumps({"python":platform.python_version(),"platform":platform.platform(),"packages":versions,
         "inputs":{f.name:{"bytes":f.stat().st_size,"sha256":v} for f,v in inputs.items()}},indent=2)+"\n")
    call("candidate-geometry.json",[HERE/"candidate_geometry.py"])
    call("common-completion.json",[HERE/"common_completion.py"])
    call("normalizations.log",[HERE/"check-manuscript-normalization.py"])
    call("stieltjes-exact.log",[ROOT/"reviews/round4/endpoint-normalization/check_exact.py"])
    call("nmr.json",[HERE/"check-nmr-covariance.py",a.nmr.resolve()])
    # Run the historical suite unchanged, retaining its freshly generated sublogs
    # before the historical runner exits its TemporaryDirectory.
    spec=importlib.util.spec_from_file_location("historical", ROOT/"reviews/round3/check_replays.py")
    historical=importlib.util.module_from_spec(spec)
    spec.loader.exec_module(historical)
    generate=historical.run
    def record(argv):
        result=generate(argv)
        if "--log" in argv:
            sublog=Path(argv[argv.index("--log")+1])
            save("replay-"+sublog.name,sublog.read_text(encoding="utf8"))
        return result
    historical.run=record
    sys.argv=[str(spec.origin),"--source-dir",str(a.kaye.resolve()),"--output",str(out/"full-replay.json")]
    historical.main()

if __name__=="__main__":
    main()


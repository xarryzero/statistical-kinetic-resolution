"""Compile the new Round 5 identities, then audit the union including both supplements."""
import argparse
import json
import os
from pathlib import Path
import re
from lean_rebuild import ROOT,HERE,run,digest

def main():
    p=argparse.ArgumentParser(description=__doc__)
    for key in ("lean","mathlib","objects","evidence"):
        p.add_argument("--"+key,type=Path,required=True)
    a=p.parse_args()
    exe,lib,out,ev=(getattr(a,k).resolve() for k in ("lean","mathlib","objects","evidence"))
    pins=json.loads((ROOT/"lean/lake-manifest.json").read_text())["packages"]
    deps=[lib if x["name"]=="mathlib" else lib/".lake/packages"/x["name"] for x in pins]
    env=dict(os.environ,LEAN_PATH=os.pathsep.join(map(str,[out,*[p/".lake/build/lib/lean" for p in deps]])))
    s=HERE/"Round5Alignment.lean"
    msg=run([exe,"-DwarningAsError=true","-o",out/"Round5Alignment.olean",s.name],HERE,env)
    modules=[p.stem for p in sorted((ROOT/"lean").glob("*.lean"))]+["EndpointNormalization","Round5Alignment"]
    template=(HERE/"kernel-union.lean.in").read_text(encoding="utf8")
    audit=out/"AuditAllRound5.lean"
    audit.write_text("\n".join("import "+m for m in modules)+"\n"+template.replace("@@MODULES@@",", ".join("`"+m for m in modules)),encoding="utf8")
    report=run([exe,"-DwarningAsError=true",audit.name],out,env)
    (ev/"lean-total-kernel.log").write_text(report,encoding="utf8")
    roots=re.findall(r"ROOT\|([^|\r\n]+)\|([^\r\n]+)",report)
    assert len(roots)==int(re.search(r"COUNT\|(\d+)",report)[1]) and len(set(roots))==len(roots)
    assert "SAFE_AXIOMS|[]" in report
    assert set(re.search(r"AXIOM_UNION\|\[([^\]]*)\]",report)[1].split(", "))=={"propext","Classical.choice","Quot.sound"}
    print("Round5Alignment.lean",digest(s),msg.strip())
    for m in ("EndpointNormalization","Round5Alignment"):
        print(m, sorted(n for mod,n in roots if mod==m))
    print("Total",len(modules),"modules",len(roots),"kernel theorems")
if __name__=="__main__":
    main()

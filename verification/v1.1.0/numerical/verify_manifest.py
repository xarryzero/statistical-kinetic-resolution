"""Verify every distributed member in an extracted package, using Python 3."""
from pathlib import Path
import hashlib

root=Path(__file__).resolve().parent
manifest=root/"SHA256SUMS.txt"
expected=set()
for line in manifest.read_text(encoding="utf-8").splitlines():
    digest, rel=line.split("  ",1)
    f=root/rel
    assert f.is_file() and hashlib.sha256(f.read_bytes()).hexdigest()==digest, rel
    expected.add(rel)
actual={f.relative_to(root).as_posix() for f in root.rglob("*") if f.is_file() and "__pycache__" not in f.parts}
assert actual==expected|{"SHA256SUMS.txt"}, sorted(actual ^ (expected|{"SHA256SUMS.txt"}))
print("Verified", len(expected), "members.")

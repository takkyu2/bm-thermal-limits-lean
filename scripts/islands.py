"""Make a disposable standalone checker input for just the six island targets.

Run from this package after the dependency restore. The new directory has no
project build products. No .git directory or older commit is needed.
"""
import hashlib
import json
from pathlib import Path
import re
import shutil
import sys
import tempfile

if not __debug__:
    raise RuntimeError("Assertions are required")

SOURCE = Path(__file__).resolve().parents[1]
NAMES = [
    "Thermal.bright",
    "Thermal.thermal_patch",
    "Thermal.packed_line",
    "Thermal.contact_rule",
    "Thermal.optical_bulk",
    "Thermal.theorem_islands",
]


def read(name):
    return (SOURCE / name).read_text()


def before(text, marker):
    assert text.count(marker) == 1, marker
    return text.partition(marker)[0].rstrip() + "\n"


def prepare(out):
    cfg = json.loads(read("comparator.json"))
    assert cfg["theorem_names"][:len(NAMES)] == NAMES
    assert "external_kernels" not in cfg
    cfg["theorem_names"] = NAMES
    (out / "comparator.json").write_text(json.dumps(cfg, indent=2) + "\n")
    for name in ("LICENSE", "lakefile.toml", "lean-toolchain", "lake-manifest.json",
                 "scripts/environment.sh", "scripts/bwrap-threads.sh",
                 "scripts/measure.py", "scripts/compare.sh"):
        (out / name).parent.mkdir(exist_ok=True)
        shutil.copy2(SOURCE / name, out / name)

    # Keep complete namespace blocks through IslandResult, followed by
    # exactly the six original private slots and their public types.
    marker = "\nnamespace Thermal\n\n/-- Energy and polarization of a finite physical system."
    header = before(read("Thermal/Statement.lean"), marker)
    challenge = read("Challenge.lean")
    declaration = "namespace Thermal\n\nprivate axiom spec_bright "
    assert challenge.count(declaration) == 1
    section = before(challenge[challenge.index(declaration):], "\nprivate axiom spec_M_edges ")
    front = before(challenge, marker)
    assert front[front.index("namespace Thermal"):] == header[header.index("namespace Thermal"):]
    (out / "Challenge.lean").write_text(front + "\n" + section + "\nend Thermal\n")

    # The six proofs are verbatim. Only their import is narrowed.
    sol = before(read("Solution.lean"), "\n/-- All three edge charges")
    assert sol.count("public import Thermal.Counterexample") == 1
    sol = sol.replace("public import Thermal.Counterexample", "public import Thermal.Islands")
    (out / "Solution.lean").write_text(sol + "\nend Thermal\n")
    for src in [section, sol]:
        assert ["Thermal." + x for x in re.findall(r"^theorem (\w+)", src, re.M)] == NAMES

    (out / "Thermal").mkdir()
    seen, todo = set(), ["Thermal.Islands"]
    while todo:
        mod = todo.pop()
        if mod in seen or mod == "Mathlib":
            continue
        assert re.fullmatch(r"Thermal\.\w+", mod), mod
        file = mod.replace(".", "/") + ".lean"
        source = header if mod == "Thermal.Statement" else read(file)
        (out / file).write_text(source)
        seen.add(mod)
        todo.extend(re.findall(r"^(?:public )?import ([\w.]+)$", source, re.M))
    assert "Thermal.Statement" in seen and "Thermal.Counterexample" not in seen
    checks = ["module", "", "import Solution", ""]
    checks.extend("#check " + t for t in NAMES)
    checks.extend("#print axioms " + t for t in NAMES)
    (out / "Axioms.lean").write_text("\n".join(checks) + "\n")
    files = sorted(p for p in out.rglob("*") if p.is_file())
    stamp = "".join(f"{hashlib.sha256(p.read_bytes()).hexdigest()}  {p.relative_to(out)}\n"
                    for p in files)
    (out / "SHA256SUMS").write_text(stamp)
    print(f"standalone inputs={len(files)} sha256={hashlib.sha256(stamp.encode()).hexdigest()}",
          file=sys.stderr)


if __name__ == "__main__":
    if not (SOURCE / ".lake/packages/mathlib/Mathlib.lean").is_file():
        raise SystemExit("Restore the pinned packages before preparing the island check")
    folder = Path(tempfile.mkdtemp(prefix="islands.", dir=SOURCE / ".lake"))
    prepare(folder)
    (folder / ".lake").mkdir()
    print(folder)

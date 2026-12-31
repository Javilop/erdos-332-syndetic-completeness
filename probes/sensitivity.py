"""Sensitivity checks for the statements, with the original proof terms held fixed."""
from pathlib import Path
import re
import subprocess as sp


CASES = [
    ("F.ncard ≤ 2*M", "F.ncard ≤ 2*M+1"),
    ("∀ i < M, ∃ x ∈ F", "∀ i ≤ M, ∃ x ∈ F"),
    ("(3:ℕ)^i", "(4:ℕ)^i"),
    ("x+(d+i)", "x+(d+2*i)"),
    ("t+y ∈ A\n\ntheorem full", "t+y+1 ∈ A\n\ntheorem full"),
    ("x < y ∧ ∀ i, ∃ t : ℕ,", "x < y ∧ ∃ t : ℕ, ∀ i,"),
    ("∀ i, z ∈ D_A (A i)", "∃ i, z ∈ D_A (A i)"),
    ("2 ≤ F.ncard ∧ F.ncard ≤ K", "3 ≤ F.ncard ∧ F.ncard ≤ K"),
    ("∃ i, passes A (P i)", "∀ i, passes A (P i)"),
    ("↔ 2*M ≤ K", "↔ 2*M < K"),
    ("d < z+(m:ℤ)", "d ≤ z+(m:ℤ)"),
    ("ncard ≤ N) →", "ncard ≤ 2*N) →"),
    ("eligible 2 F", "eligible 1 F"),
    ("¬∀ z : ℤ", "∀ z : ℤ"),
    ("x+z=2*y", "x+z=3*y"),
]


def run(wd, flags):
    raw = (wd / "ProbeAudit.lean").read_text().split("#print axioms", 1)[0]
    for old, new in CASES:
        if raw.count(old) != 1 or old == new:
            raise ValueError("ambiguous control " + old)
        (wd / "Altered.lean").write_text(raw.replace(old, new))
        t = sp.run([*flags, "Altered.lean"], cwd=wd, text=True, stdout=sp.PIPE,
                   stderr=sp.STDOUT)
        errors = re.findall(r"^.*?error(?:\([^)]*\))?: (.*)$", t.stdout, re.M)
        if t.returncode != 1 or not errors or not all(re.match(
                r"(?:Application type mismatch|Type mismatch|Tactic .+ failed|Invalid argument|Invalid .*constructor|unsolved goals)", msg)
                for msg in errors):
            print(t.stdout[:1200])
            raise ValueError("unexpected control result for " + old)
        print("PASS proof rejected after changing", repr(old))


if __name__ == "__main__":
    run(Path.cwd(), ["lean", "-j1", "-s65520", "-E", "hasSorry", "-DwarningAsError=true"])

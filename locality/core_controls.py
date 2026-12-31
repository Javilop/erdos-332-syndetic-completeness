"""Sensitivity checks for the statements, with the original proof terms held fixed."""
from pathlib import Path
import re
import subprocess as sp


CASES = [
    ("∀ j < M, ∃ x ∈ F", "∀ j ≤ M, ∃ x ∈ F"),
    ("x+(d+j)", "x+(d+2*j)"),
    ("∃ d : ℕ, 0 < d", "∃ d : ℕ, 1 < d"),
    ("∀ d ∈ distances F, R < d", "∀ d ∈ distances F, R ≤ d"),
    ("∃ i R, satisfies A i R", "∃ i, ∀ R, satisfies A i R"),
    ("∃ i R, ∀ A : Set ℕ", "∀ i, ∃ R, ∀ A : Set ℕ"),
    ("(∀ k < M, ¬gap k A) → ∃ i", "(∀ k ≤ M, ¬gap k A) → ∃ i"),
    ("(∀ F ∈ farPart (P i) R, run M", "(∀ F ∈ farPart (P i) R, run (M+1)"),
    ("2*M ≤ F.ncard", "2*M < F.ncard"),
    ("↔ 2*M ≤ K", "↔ 2*M < K"),
    ("F.ncard ≤ K", "F.ncard ≤ K+1"),
    ("∃ i R, two A (farPart", "∃ i, ∀ R, two A (farPart"),
    ("eligible 1 F", "eligible 2 F"),
    ("bound (L+1) A", "bound L A"),
    ("2*L ≤ b-a", "2*L < b-a"),
    ("hit A {0,L,2*L+1}", "hit A {0,L,L+1}"),
    ("x = 0 ∧ y = 2*L+1", "x = L ∧ y = 2*L+1"),
    ("z ∈ D_A A) ∧ ∀ i, ¬P i A", "z ∈ D_A A) ∧ ∀ i, P i A"),
    ("F.Finite → ¬P i F", "F.Finite → P i F"),
]


def run(wd, flags):
    raw = (wd / "CoreAudit.lean").read_text().split("#print axioms", 1)[0]
    for old, new in CASES:
        if raw.count(old) != 1 or old == new:
            raise ValueError("ambiguous control " + old)
        (wd / "AlteredCore.lean").write_text(raw.replace(old, new))
        t = sp.run([*flags, "AlteredCore.lean"], cwd=wd, text=True, stdout=sp.PIPE,
                   stderr=sp.STDOUT)
        errors = re.findall(r"^.*?error(?:\([^)]*\))?: (.*)$", t.stdout, re.M)
        if t.returncode != 1 or not errors or not all(re.match(
                r"(?:Application type mismatch|Type mismatch|Tactic .+ failed|Invalid argument|Invalid .*constructor|Invalid `⟨.*⟩` notation: The expected type|unsolved goals)", msg)
                for msg in errors):
            print(t.stdout[:1200])
            raise ValueError("unexpected control result for " + old)
        print("PASS proof rejected after changing", repr(old))


if __name__ == "__main__":
    run(Path.cwd(), ["lean", "-j1", "-s65520", "-E", "hasSorry", "-DwarningAsError=true"])

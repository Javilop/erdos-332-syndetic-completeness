"""Sensitivity checks for the statements, with the original proof terms held fixed."""
from pathlib import Path
import re
import subprocess as sp


CASES = [('hm : 2 ≤ M', 'hm : 1 ≤ M'),
 ('∀ k < M, ¬bound k A', '∀ k ≤ M, ¬bound k A'),
 ('L > R, ∃ A ⊆ C', 'L ≥ R, ∃ A ⊆ C'),
 ('bound (L+1) A ∧', 'bound L A ∧'),
 ('∃ i, ∀ F ∈ P i', '∀ i, ∀ F ∈ P i'),
 ('↔ M = 1', '↔ M = 2'),
 ('→ bound (B i) A', '→ bound (B i+1) A'),
 ('fixedSpan P (Ico n (n+B))', 'fixedSpan P (Ico n (n+B+1))'),
 ('BanachZero A ∧ bound (B+1)', 'BanachZero A ∧ bound B'),
 ('¬certificate P B', '¬certificate P (B+1)'),
 ('∀ n ≥ b, ∃ d ∈', '∀ n > b, ∃ d ∈'),
 ('a+d} : Set ℕ', 'a+2*d} : Set ℕ'),
 ('bound (2*b-1) A', 'bound (2*b-2) A'),
 ('2*b-1 ≤ d', '2*b ≤ d'),
 ('pairCheck (ladder b q) k ↔ b ≤ k', 'pairCheck (ladder b q) k ↔ b < k'),
 ('hi : q ≤ 2*b-1', 'hi : q ≤ 2*b')]


def run(wd, flags):
    raw = (wd / "WallAudit.lean").read_text().split("#print axioms", 1)[0]
    for old, new in CASES:
        if raw.count(old) != 1 or old == new:
            raise ValueError("ambiguous control " + old)
        (wd / "AlteredWall.lean").write_text(raw.replace(old, new))
        t = sp.run([*flags, "AlteredWall.lean"], cwd=wd, text=True, stdout=sp.PIPE,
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

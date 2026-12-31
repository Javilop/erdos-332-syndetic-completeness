"""Sensitivity checks for the statements, with the original proof terms held fixed."""
from pathlib import Path
import re
import subprocess as sp


CASES = [('k*p < q → rankAtLeast A (k+1)', 'k*p ≤ q → rankAtLeast A (k+1)'),
 ('rankAtLeast A (k+1) :=\n  exact_threshold',
  'rankAtLeast A (k+2) :=\n  exact_threshold'),
 ('attainable A 1 k ↔', 'attainable A 1 (k+1) ↔'),
 ('attainable A 0 1 ↔', 'attainable A 1 1 ↔'),
 ('StrictMono (sample g A)', 'StrictAnti (sample g A)'),
 ('Set.range (sample g A) ⊆ A', 'A ⊆ Set.range (sample g A)'),
 ('g i ≤ sample g A i', 'g i < sample g A i'),
 ('zeroBanach (Set.range (sample g A))', 'zeroBanach A'),
 ('sample g (initial A n) i = sample g A i',
  'sample g (initial A n) i = sample g A (i+1)'),
 ('sound (sample g A) p q', 'sound (sample g A) 0 q'),
 ('movingAbove (sample g A) p q X', 'movingAbove (sample g A) p (q+1) X'),
 ('above e p q B', 'above e q p B'),
 ('¬HasBoundedGaps (D_A B)', 'HasBoundedGaps (D_A B)'),
 ('q ≤ 2*p ∧ exactWidth', 'q < 2*p ∧ exactWidth'),
 ('q ≤ 2*p ∧ exactWidth A m', 'q ≤ 3*p ∧ exactWidth A m'),
 ('exactWidth B m :=', 'exactWidth B (m+1) :='),
 ('D_A (model k) = Set.univ', 'D_A (model k) = ∅'),
 ('q ≤ k*p)', 'q < k*p)'),
 ('attainable (model 0) 0 1', 'attainable (model 0) 0 2'),
 ('attainable (model 1) p q', 'attainable (model 2) p q'),
 ('¬zeroBanach X → movingAbove', 'zeroBanach X → movingAbove'),
 ('zeroBanach X ∧ movingAbove', '¬zeroBanach X ∧ movingAbove'),
 ('(fixedList g) 0 1 X → HasBoundedGaps',
  '(fixedList g) 0 1 X → ¬HasBoundedGaps'),
 ('erdos_332.answer A ↔ HasBoundedGaps',
  'erdos_332.answer A ↔ ¬HasBoundedGaps')]

def run(wd, flags):
    raw = (wd / "EraseAudit.lean").read_text().split("#print axioms", 1)[0]
    for old, new in CASES:
        if raw.count(old) != 1 or old == new:
            raise ValueError("ambiguous control " + old)
        (wd / "AlteredErase.lean").write_text(raw.replace(old, new))
        t = sp.run([*flags, "AlteredErase.lean"], cwd=wd, text=True, stdout=sp.PIPE,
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

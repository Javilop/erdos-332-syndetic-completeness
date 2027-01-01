"""Sensitivity checks for the statements, with the original proof terms held fixed."""
from pathlib import Path
import re
import subprocess as sp


CASES = [('tolerance A R ≤ allowance (obstruction A R)) →',
  'tolerance A R ≥ allowance (obstruction A R)) →'),
 ('i < (4*R^2+2)^3', 'i < R'),
 ('obstruction A R = obstruction B R', 'obstruction A R = obstruction B (R+1)'),
 ('tolerance A R = tolerance B R', 'tolerance A R = tolerance B R + 1'),
 ('IsClosed {a : Tape | twoNumbers', 'IsOpen {a : Tape | twoNumbers'),
 ('A ⊆ B → twoNumbers A', 'B ⊆ A → twoNumbers A'),
 ('r 1) → exactWidth A (allowance r)', 'r 1) → exactWidth A (allowance r - 1)'),
 ('¬stripe A N r 1', 'stripe A N r 1'),
 ('obstruction A R = r ∧', 'obstruction A R = r+1 ∧'),
 ('m < allowance r, ¬exactWidth', 'm ≤ allowance r, ¬exactWidth'),
 ('traceSet b ⊆ A', 'A ⊆ traceSet b'),
 ('tape (traceSet b) ∉ K j', 'tape (traceSet b) ∈ K j'),
 ('¬ Fixed.erdos_332.answer A', 'Fixed.erdos_332.answer A'),
 ('stops T ∧ passes T (tape A)', 'passes T (tape A)'),
 ('stops (table P) ↔ secure P', 'stops (table P) ↔ ¬secure P'),
 ('pending (table P) = floorTree P', 'pending (table P) ≠ floorTree P'),
 ('∧ L ⊆ K) ↔\n      ∃ T', '∧ K ⊆ L) ↔\n      ∃ T'),
 ('explicit a i g', 'explicit a (i+1) g'),
 ('erdos_332.answer A ↔ HasBoundedGaps',
  'erdos_332.answer A ↔ ¬HasBoundedGaps'),
 ('¬acceptsClosed R A ∧', 'acceptsClosed R A ∧'),
 ('finishes T m ∧', 'finishes T (m+1) ∧'),
 ('↔ below (shapeTree W) o', '↔ below (shapeTree W) (o+1)'),
 ('secure (testTree W) ↔ Acc', 'secure (testTree W) ↔ ¬Acc')]

def run(wd, flags):
    raw = (wd / "BarAudit.lean").read_text().split("#print axioms", 1)[0]
    for old, new in CASES:
        if raw.count(old) != 1 or old == new:
            raise ValueError("ambiguous control " + old)
        (wd / "AlteredBar.lean").write_text(raw.replace(old, new))
        t = sp.run([*flags, "AlteredBar.lean"], cwd=wd, text=True, stdout=sp.PIPE,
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

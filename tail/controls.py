"""Sensitivity checks for the statements, with the original proof terms held fixed."""
from pathlib import Path
import re
import subprocess as sp


CASES = [('tolerance A R ≤ allowance (obstruction (trim A R) R)) →',
  'tolerance A R ≥ allowance (obstruction (trim A R) R)) →'),
 ('eventual A ↔ eventual B', 'eventual A ↔ ¬eventual B'),
 ('broad {x | eventual (points x)}', 'broad {x | ¬eventual (points x)}'),
 ('broad {x | stable (points x)}', 'broad {x | ¬stable (points x)}'),
 ('¬ pass edited R', 'pass edited R'),
 ('inspect A 2 R ↔', 'inspect A 3 R ↔'),
 ('test A N k R ↔ R < greedy', 'test A N k R ↔ R ≤ greedy'),
 ('horizon R ≤ 2^k * mass', 'horizon R ≤ 2^(k+1) * mass'),
 ('horizon R ≤ 4 * hits', 'horizon R ≤ 5 * hits'),
 ('lowerAbove A 2 →', 'lowerAbove A 3 →'),
 ('((4*q+40)*n) = n*q', '((4*q+40)*n) = n*q+1'),
 ('trim (mask q) u) N 2 R', 'trim (mask q) u) N 3 R'),
 ('∀ R, ∃ u, test (trim A (u+R)) (u+horizon R) k R',
  '∀ R, ∃ u, test (trim A (u+R)) (u+horizon R) (k-1) R'),
 ('positive A → Lift.erdos_332.answer A',
  'positive A → ¬ Lift.erdos_332.answer A'),
 ('∀ R ≥ t, ∃ u, R < greedy', '∀ R ≥ t, ∃ u, R ≤ greedy'),
 ('¬ positive sample', 'positive sample'),
 ('¬lifted (dust horizon)', 'lifted (dust horizon)'),
 ('hard P ∧ ¬PiThree P', 'hard P ∧ PiThree P'),
 ('¬ PiThree {a | lifted', 'PiThree {a | lifted'),
 ('D_A (dust F) = Set.univ', 'D_A (dust F) ≠ Set.univ'),
 ('R k) ↔ HasBoundedGaps', 'R k) ↔ ¬HasBoundedGaps')]

def run(wd, flags):
    raw = (wd / "TailAudit.lean").read_text().split("#print axioms", 1)[0]
    for old, new in CASES:
        if raw.count(old) != 1 or old == new:
            raise ValueError("ambiguous control " + old)
        (wd / "AlteredTail.lean").write_text(raw.replace(old, new))
        t = sp.run([*flags, "AlteredTail.lean"], cwd=wd, text=True, stdout=sp.PIPE,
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

"""Sensitivity checks for the statements, with the original proof terms held fixed."""
from pathlib import Path
import re
import subprocess as sp


CASES = [('fits e L T ↔', 'fits L e T ↔'),
 ('meets e L B ∧ avoids B T', 'meets e L B ∧ avoids T B'),
 ('passes e L ↔ ∀ A', 'passes L e ↔ ∀ A'),
 ('∀ A, meets e L A → HasBoundedGaps', '∀ A, meets L e A → HasBoundedGaps'),
 ('passesAt e L m ↔', 'passesAt e L (m+1) ↔'),
 ('halfTest e m ↔', 'halfTest e (m+1) ↔'),
 ('z ≤ d ∧', 'z < d ∧'),
 ('d < z+(m : ℤ)', 'd ≤ z+(m : ℤ)'),
 ('halfTest e m ∧ majority e A', 'halfTest e m ∧ ¬majority e A'),
 ('erdos_332.answer A →', 'True →'),
 ('erdos_332.answer A ↔', '¬erdos_332.answer A ↔'),
 ('controls G ↔ ∀ A', '¬controls G ↔ ∀ A'),
 ('Ico z (z+m)', 'Ico (z+1) (z+m)'),
 ('independent G T ↔', '¬independent G T ↔'),
 ('missing A = T', 'missing A = ∅'),
 ("hits (e ⁻¹' B) (2*j) = j", "hits (e ⁻¹' B) (2*j) = j+1"),
 ('leastAt A (n+1)', 'leastAt A (n+2)'),
 ("hits (e ⁻¹' A) (4*j) = 3*j) ∧ leastAt",
  "hits (e ⁻¹' A) (4*j) = 4*j) ∧ leastAt"),
 ('(quota 2) A', '(quota 1) A'),
 ('↔ ¬clique G) :=', '↔ clique G) :='),
 ('flexible e L B →', 'flexible L e B →'),
 ('mobileMajority e B → HasBoundedGaps (D_A B) :=',
  'True → HasBoundedGaps (D_A B) :='),
 ('¬clique H) :=', 'clique H) :='),
 ('movable A ↔', '¬movable A ↔'),
 ('goalTest E L Q ↔', 'goalTest L E Q ↔'),
 ('recurrent A ⊆ survives T', 'survives T ⊆ recurrent A'),
 ('∧ goalTest E L Q ∧', '∧ goalTest L E Q ∧')]

def run(wd, flags):
    raw = (wd / "QuotaAudit.lean").read_text().split("#print axioms", 1)[0]
    for old, new in CASES:
        if raw.count(old) != 1 or old == new:
            raise ValueError("ambiguous control " + old)
        (wd / "AlteredQuota.lean").write_text(raw.replace(old, new))
        t = sp.run([*flags, "AlteredQuota.lean"], cwd=wd, text=True, stdout=sp.PIPE,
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

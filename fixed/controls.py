"""Sensitivity checks for the statements, with the original proof terms held fixed."""
from pathlib import Path
import re
import subprocess as sp


CASES = [('∀ s ∈ bank (t+1) c', '∃ s ∈ bank (t+1) c'),
 ('(m+1)*s.length ≤ 2*price m', '(m+1)*s.length < 2*price m'),
 ('0 < m ∧ ∃ k, ∀ t ≥ k', '0 ≤ m ∧ ∃ k, ∀ t ≥ k'),
 ('∃ c, issued t c ∧', '∃ c, issued t (c+1) ∧'),
 ('d < z+(m : ℤ)', 'd < z+(m : ℤ)-1'),
 ('issued t c → c ≤ U', 'issued t c → c = U'),
 ('receipt (t,c,r) = true', 'receipt (t,c,r) = false'),
 ('IsClosed (tailClass i)', 'IsOpen (tailClass i)'),
 ('⋃ i, tailClass i', '⋂ i, tailClass i'),
 ('∀ j ≥ k, b j = false', '∀ j ≥ k, b j = true'),
 ('ha : REPred (fun n => n ∈ A)', 'ha : REPred (fun n => n ∉ A)'),
 ('lower (tape A) m ↔ target A m', 'lower (tape A) m ↔ target A (m+1)'),
 ('∀ᵐ w ∂μ, ∀ m : ℕ', '∀ w, ∀ m : ℕ'),
 ('upper (tape (X w)) m ↔ target (X w) m',
  'upper (tape (X w)) m ↔ target (X w) (m+1)'),
 ('qualified X m \\ insured X m t', 'insured X m t \\ qualified X m'),
 ('(2⁻¹ : ℝ≥0∞)^t', '(2⁻¹ : ℝ≥0∞)^(t+1)'),
 ('¬acceptsClosed R A ∧', 'acceptsClosed R A ∧'),
 ('j (footprint x j) ≤ x j', 'j (footprint x j) = x j'),
 ('scores row (tape A) m ↔ exactWidth A m',
  'scores row (tape A) m ↔ exactWidth A (m+1)'),
 ('escapes f → ¬Computable f', 'escapes f → Computable f'),
 ('capturable {B | projection B A}', 'capturable {B | projection A B}'),
 ('capturable C → C ⊆ maximal', 'capturable C → maximal ⊆ C'),
 ('exactOn C ↔ nonhalting ∉ C', 'exactOn C ↔ nonhalting ∈ C'),
 ('projection A nonhalting ∧ ¬REPred', 'projection A nonhalting ∧ REPred')]

def run(wd, flags):
    raw = (wd / "FixAudit.lean").read_text().split("#print axioms", 1)[0]
    for old, new in CASES:
        if raw.count(old) != 1 or old == new:
            raise ValueError("ambiguous control " + old)
        (wd / "AlteredFix.lean").write_text(raw.replace(old, new))
        t = sp.run([*flags, "AlteredFix.lean"], cwd=wd, text=True, stdout=sp.PIPE,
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

"""Sensitivity checks for the statements, with the original proof terms held fixed."""
from pathlib import Path
import re
import subprocess as sp


CASES = [('∀ s ∈ board (tape A) n', '∃ s ∈ board (tape A) n'),
 ('(p+1)*s.length ≤ 2*p*count', '(p+1)*s.length < 2*p*count'),
 ('0 < p ∧ ∀ K', '0 ≤ p ∧ ∀ K'),
 ('d < z+(m : ℤ)', 'd < z+(m : ℤ)-1'),
 ('clears (output b) (tape B) m) : exactWidth B m',
  'clears (output b) (tape B) (m+1)) : exactWidth B m'),
 ('exactWidth B (m+2*q)', 'exactWidth B (m+q)'),
 ('∃ b, clears (output b) (tape A)', '∀ b, clears (output b) (tape A)'),
 ('0 ↔ A.Infinite', '0 ↔ A.Finite'),
 ('output b n = offer n ∨', 'output b n = offer n ∧'),
 ('i < clock n, a i = c i', 'i < n, a i = c i'),
 ('sortedFrom (depth b n)', 'sortedFrom (depth b n+1)'),
 ('2 * depth b n ≤ s.length', '3 * depth b n ≤ s.length'),
 ('depth b n ≤ n+1', 'depth b n ≤ n'),
 ('K < (output b n).length', 'K > (output b n).length'),
 ('else ¬nullDensity A', 'else nullDensity A'),
 ('room b w f ∧', 'room w b f ∧'),
 ('scores r (tape B) (2*p)', 'scores r (tape B) p'),
 ('hole B A z (j+1)', 'hole A B z (j+1)'),
 ('∀ i, ¬majorityAt', '∀ i, majorityAt'),
 ('∀ p, ∃ C, ∀ n ≥ C', '∃ C, ∀ p, ∀ n ≥ C'),
 ('¬R p n A', 'R p n A'),
 ('¬accepts M p A', 'accepts M p A'),
 ('j+g j ≤ x j', 'j+g j = x j')]

def run(wd, flags):
    raw = (wd / "LawAudit.lean").read_text().split("#print axioms", 1)[0]
    for old, new in CASES:
        if raw.count(old) != 1 or old == new:
            raise ValueError("ambiguous control " + old)
        (wd / "AlteredLaw.lean").write_text(raw.replace(old, new))
        t = sp.run([*flags, "AlteredLaw.lean"], cwd=wd, text=True, stdout=sp.PIPE,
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

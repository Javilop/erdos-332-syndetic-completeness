"""Sensitivity checks for the statements, with the original proof terms held fixed."""
from pathlib import Path
import re
import subprocess as sp


CASES = [('pass g a n = pass g c n', 'pass g a n = pass g c (n+1)'),
 ('pass g a n i = sample g A i', 'pass g a n i = sample g A (i+1)'),
 ('a 4 0 = 2', 'a 4 0 = 0'),
 ('StrictMono (sample g A)', 'StrictAnti (sample g A)'),
 ('Set.range (sample g A) ⊆ A', 'A ⊆ Set.range (sample g A)'),
 ('g i ≤ sample g A i', 'g i < sample g A i'),
 ('(2*j+1) + (j+1)', '(2*j+1) + (j+2)'),
 ('majority (sample g A) B', '¬majority (sample g A) B'),
 ('moved (sample g A) (quota p) B', '¬moved (sample g A) (quota p) B'),
 ('exactWidth B (m+2*b)', 'exactWidth B (m+b)'),
 ('halfTest (sample g A) m', 'halfTest (sample g A) (m+1)'),
 ('z ≤ d ∧', 'z < d ∧'),
 ('d < z+(m : ℤ)', 'd ≤ z+(m : ℤ)'),
 ('passes (sample g A) (quota p)', 'passes (sample g A) (quota 0)'),
 ('Q (fun i => recurrent (A i))', 'Q (fun _ => ∅)'),
 ('erdos_332.answer A ↔', 'erdos_332.answer A →'),
 ('D_A A = Set.univ', 'D_A A = ∅'),
 ('D_A B = {0}', 'D_A B = Set.univ'),
 ('negligible (E i A) (A \\ B)', '¬negligible (E i A) (A \\ B)'),
 ('indistinguishable E A B', 'indistinguishable E B A'),
 ('localOnGood E → ¬covers E', 'localOnGood E → covers E')]

def run(wd, flags):
    raw = (wd / "SelectAudit.lean").read_text().split("#print axioms", 1)[0]
    for old, new in CASES:
        if raw.count(old) != 1 or old == new:
            raise ValueError("ambiguous control " + old)
        (wd / "AlteredSelect.lean").write_text(raw.replace(old, new))
        t = sp.run([*flags, "AlteredSelect.lean"], cwd=wd, text=True, stdout=sp.PIPE,
                   stderr=sp.STDOUT)
        errors = re.findall(r"^.*?error(?:\([^)]*\))?: (.*)$", t.stdout, re.M)
        if old == "a 4 0 = 2":
            if (t.returncode != 1 or errors != ["Tactic `decide` proved that the proposition"]
                    or "is false" not in t.stdout):
                raise ValueError("the altered finite computation should be false")
            print("PASS proof rejected after changing", repr(old))
            continue
        if t.returncode != 1 or not errors or not all(re.match(
                r"(?:Application type mismatch|Type mismatch|Tactic .+ failed|Invalid argument|Invalid .*constructor|Invalid `⟨.*⟩` notation: The expected type|unsolved goals)", msg)
                for msg in errors):
            print(t.stdout[:1200])
            raise ValueError("unexpected control result for " + old)
        print("PASS proof rejected after changing", repr(old))


if __name__ == "__main__":
    run(Path.cwd(), ["lean", "-j1", "-s65520", "-E", "hasSorry", "-DwarningAsError=true"])

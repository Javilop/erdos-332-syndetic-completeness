"""Sensitivity checks for the statements, with the original proof terms held fixed."""
from pathlib import Path
import re
import subprocess as sp


CASES = [('StrictMono (master g)', 'StrictAnti (master g)'),
 ('g i ≤ master g i', 'g i < master g i'),
 ('zeroBanach (Set.range (master g))', '¬zeroBanach (Set.range (master g))'),
 ('¬zeroBanach X →', 'zeroBanach X →'),
 ('HasBoundedGaps {d : ℤ | ∀ i', 'HasBoundedGaps {d : ℤ | ∃ i'),
 ('erdos_332.answer X →', '(¬erdos_332.answer X) →'),
 ('Set.range (sample g R) ⊆ R', 'R ⊆ Set.range (sample g R)'),
 ('sample g (initial R n) j = sample g R j',
  'sample g (initial R n) j = sample g R (j+1)'),
 ('shifted (sample g R) p q X', 'shifted (sample g R) q p X'),
 ('¬avoids X U', 'avoids X U'),
 ('B ⊆ Set.range e', 'Set.range e ⊆ B'),
 ('k*p < q →', 'k*p ≤ q →'),
 ('atMost R (T ∩ S) p q', 'atMost R (T ∪ S) p q'),
 ('possible R p q Q ↔ criterion R p q Q',
  'possible R p q Q ↔ criterion R q p Q'),
 ('thick {d | ∃ i, d ∈ U i}', 'thick {d | ∀ i, d ∈ U i}'),
 ('¬atMost (R i) (U i)', 'atMost (R i) (U i)'),
 ('q i ≤ 2*p i', 'q i < 2*p i'),
 ('width R m :=', 'width R (m+1) :='),
 ('barrier k p q ↔ ∀ A', 'barrier (k+1) p q ↔ ∀ A'),
 ('D_A A = Set.univ', 'D_A A = ∅'),
 ('¬rankAtLeast A (k+1)', 'rankAtLeast A (k+1)'),
 ('barrier 6 (fun _ : Bool => 1)', 'barrier 5 (fun _ : Bool => 1)'),
 ('¬barrier 5 (fun _ : Bool => 1)', '¬barrier 6 (fun _ : Bool => 1)'),
 ('barrier 5 (fun _ : Bool => 2)', 'barrier 4 (fun _ : Bool => 2)'),
 ('¬barrier 4 (fun _ : Bool => 2)', '¬barrier 5 (fun _ : Bool => 2)'),
 ('attainable R 0 1 ↔', 'attainable R 1 2 ↔')]

def run(wd, flags):
    raw = (wd / "HallAudit.lean").read_text().split("#print axioms", 1)[0]
    for old, new in CASES:
        if raw.count(old) != 1 or old == new:
            raise ValueError("ambiguous control " + old)
        (wd / "AlteredHall.lean").write_text(raw.replace(old, new))
        t = sp.run([*flags, "AlteredHall.lean"], cwd=wd, text=True, stdout=sp.PIPE,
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

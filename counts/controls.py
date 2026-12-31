"""Sensitivity checks for the statements, with the original proof terms held fixed."""
from pathlib import Path
import re
import subprocess as sp


CASES = [('s+z :=', 's+z+1 :='),
 ('∃ s : ℤ, ∀ z ∈ T', '∀ s : ℤ, ∀ z ∈ T'),
 ('(x:ℤ)-y=s', '(x:ℤ)+y=s'),
 ('width M (joint', 'width (M+1) (joint'),
 ('width M {z | ∀ i, z ∈ ordinary', 'width (M+1) {z | ∀ i, z ∈ ordinary'),
 ('∀ j, ∀ N : ℕ', '∀ j, ∃ N : ℕ'),
 ('N ≤ a i ∧ N ≤ b i', 'N < a i ∧ N ≤ b i'),
 ('delta a b=y', 'delta b a=y'),
 ('y i-x i ≤ (K:ℤ)', 'y i-x i < (K:ℤ)'),
 ('0 < M ∧ ∀ F', '1 < M ∧ ∀ F'),
 ('y ∈ F, x < y', 'y ∈ F, x ≤ y'),
 ('t+y ∈ input', 't+x ∈ input'),
 ('∃ K : ℕ, ∀ x : Grid', '∀ K : ℕ, ∀ x : Grid'),
 ('width M (core (cyclic', 'width (M+1) (core (cyclic'),
 ('x+z=2*y', 'x+z=3*y'),
 ('x=y :=\n  thin', 'x=z :=\n  thin')]

def run(wd, flags):
    raw = (wd / "CountAudit.lean").read_text().split("#print axioms", 1)[0]
    for old, new in CASES:
        if raw.count(old) != 1 or old == new:
            raise ValueError("ambiguous control " + old)
        (wd / "AlteredCount.lean").write_text(raw.replace(old, new))
        t = sp.run([*flags, "AlteredCount.lean"], cwd=wd, text=True, stdout=sp.PIPE,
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

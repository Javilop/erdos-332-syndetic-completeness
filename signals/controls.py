"""Sensitivity checks for the statements, with the original proof terms held fixed."""
from pathlib import Path
import re
import subprocess as sp


CASES = [('L + 2*ds.length', 'L + 3*ds.length'),
 ('= 2*mass ds', '= 3*mass ds'),
 ('= 2*energy ds', '= 4*energy ds'),
 ('reaches A p q ↔ ∃', 'reaches A q p ↔ ∃'),
 ('q*M^2 ≤ p ∧', 'q*M^2 < p ∧'),
 ('z ≤ s ∧', 'z < s ∧'),
 ('s < z+(M:ℤ)', 's ≤ z+(M:ℤ)'),
 ('∀ k < M', '∀ k ≤ M'),
 ('↔ q*M^2 ≤ p :=', '↔ q*M^2+1 ≤ p :='),
 ('connected A M ↔ ∀', 'connected A (M+1) ↔ ∀'),
 ('z ≤ d ∧', 'z < d ∧'),
 ('node A M N', 'node A N M'),
 ('X (f 0) = 0', 'X (f 0) = 1'),
 ('∀ i, step (f i) (f (i+1))', '∀ i, step (f (i+1)) (f i)'),
 ('quadratic A M ↔', 'quadratic A (M+1) ↔'),
 ('0 < M ∧ connected', '1 < M ∧ connected'),
 ('erdos_332.answer A →', 'True →'),
 ('∀ k < 4', '∀ k ≤ 4'),
 ('x+4 ≤ y', 'x+3 ≤ y')]

def run(wd, flags):
    raw = (wd / "SignalAudit.lean").read_text().split("#print axioms", 1)[0]
    for old, new in CASES:
        if raw.count(old) != 1 or old == new:
            raise ValueError("ambiguous control " + old)
        (wd / "AlteredSignal.lean").write_text(raw.replace(old, new))
        t = sp.run([*flags, "AlteredSignal.lean"], cwd=wd, text=True, stdout=sp.PIPE,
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

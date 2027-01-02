"""Print a Lean transcript of the 49 contradiction certificates."""
from pathlib import Path
import json

root = Path(__file__).resolve().parent
cs = json.loads((root / 'cycles.json').read_text())
print("""import ReturnCycle

/-! Contradiction chains for the 47-position bound. Reproduce from
cycles.json with mk_cycles.py. Only the Lean kernel checks are trusted. -/
namespace Erdos332.Returns
set_option autoImplicit false
set_option maxHeartbeats 800000
""")
groups = []
for k in range(0, len(cs), 5):
    rows = cs[k:k+5]
    name = f"cover{k//5}"
    groups.append(name)
    print(f"private theorem {name} : Excludes {rows[0][0]} {rows[-1][1]} := by")
    print("  exact checked _ _ [")
    cert = []
    for lo, hi, path in rows:
        steps = ",".join(f"({j},{w})" for i,w,j in path)
        cert.append(f"    ({hi},{path[0][0]},[{steps}])")
    print(",\n".join(cert) + "] (by decide) (by decide +kernel)\n")
print("theorem upper_checked : Excludes 0 500000 :=\n  " + ".glue ".join(groups[:2]) +
      ''.join(f" |>.glue {g}" for g in groups[2:]) + "\n\nend Erdos332.Returns")

"""Check the periodic witness from SplitLower.lean independently using Python sets."""
from pathlib import Path
import re


def check(ok):
    if not ok:
        raise ValueError("periodic example")


def main():
    source = Path(__file__).with_name("SplitLower.lean").read_text()
    table = source.split("def residues : List ℕ :=",1)[1].split("def sample",1)[0].strip()
    check(re.fullmatch(r"\[[\d,\s]+\]",table))
    a = [int(x) for x in table[1:-1].split(",")]
    check(len(a) == 34 and a == sorted(set(a)) and min(a) >= 0 and max(a) < 1024)
    for factor in (1,-2):
        hit = [(factor*int(format(i,"b"),4))%1024 in a for i in range(32)]
        check(all(u or v for u,v in zip(hit,hit[1:]+hit[:1])))
        print(factor,sum(hit),"hits per 32 positions")
    d = sorted({(x-y)%1024 for x in a for y in a})
    check(109 in d and 115 in d and set(d).isdisjoint(range(110,115)))
    gaps = [(v-u,u) for u,v in zip(d,d[1:]+[1024])]
    check(max(gaps)[0] == 6)
    print("SPLIT periodic OK",len(d),"residues of differences, width six after",
          [u for g,u in gaps if g==6])


if __name__ == "__main__":
    main()

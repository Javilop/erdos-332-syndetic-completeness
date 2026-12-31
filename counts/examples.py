"""Independent finite checks for the count-filter paper. All comparisons are exact."""
import importlib.util
import itertools
from pathlib import Path
import sys
import time

if not __debug__:
    raise RuntimeError("run without -O")


def load(module):
    p = Path(__file__).with_name(module+".py")
    spec = importlib.util.spec_from_file_location(module, p)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


model = load("counts")
reference = load("independent")


def family(r, q=6, v=1, parallel=False):
    row = "x,y,z"+"".join(",u"+str(i) for i in range(3,r))
    plane = ("x=y+1" if parallel else "x=z")
    return f"{{[{row}]: (x=y and x%{q}=0) or ({plane} and x%{q}={v})}}"


def faces(q,n):
    terms = [f"(x=y and x<=z and x%{q}=0)", f"(x=z and x<=y and x%{q}={1%q})",
             f"(y=z and y<=x and y%{q}={2%q})"]
    return "{[x,y,z]: "+" or ".join(terms[:n])+"}"


def measured(*specs):
    return model.compute(*specs)["m"]


def check_cyclic():
    count = 0
    for q in range(1,6):
        for w in [(1,), (1,0), (0,1), (2,1), (1,0,0), (2,0,1)]:
            row = ",".join("x"+str(i) for i in range(len(w)))
            phi = "+".join(str(a)+"*x"+str(i) for i,a in enumerate(w))
            for mask in range(1 << q):
                U = {k for k in range(q) if mask>>k&1}
                desc = " or ".join(f"({phi})%{q}={k}" for k in sorted(U)) or "0=1"
                filt = "{["+row+"]: "+desc+"}"
                good = {(b-a)%q for a,b in itertools.product(U,repeat=2)}
                result = measured(filt)
                expected = reference.cyclic_gap(q,w,good)
                assert result==expected, (q,w,U,result,expected)
                # The core itself need not be symmetric in this unit test.
                got = model.measure(model.isl.Set(filt))["m"]
                want = reference.cyclic_gap(q,w,U)
                assert got==want,(q,w,U,got,want)
                count += 1
    print("PASS",count,"periodic filters and",count,"arbitrary masks vs digit enumeration and carry BFS")


def main():
    start = time.monotonic()
    print("Interpreter",sys.version.split()[0],"islpy",model.isl.__version__)
    assert measured("{[x]:0=1}") is None
    assert measured("{[x]:x<=101}") is None
    assert measured("{[x,y]:x=0}") is None
    assert measured("{[x,y]:x=y}") is None
    assert measured("{[x,y]:x>=y}") == 1
    assert measured("{[x,y,z]: x=y and x%6=0}") is None
    assert measured("{[x,y,z]: x=z and x%6=1}") is None
    assert measured("{[x,y,z]: x=y and x%6=0 or x=z and x%6=1}") == 59
    assert measured(family(3),family(3,v=2)) is None
    assert measured(family(3),family(3)) == 59
    # Finite exceptions and small-coordinate branches may not change m.
    assert measured("{[x,y,z]: (x=y and x%6=0) or (x=z and x%6=1) or x<=23}") == 59
    for r in range(3,9):
        R = model.compute(family(r))
        assert R["m"] == 2*3**r+5
        assert measured(family(r,parallel=True)) is None
        reference.explicit(r)
        print("PASS r",r,"m",R["m"],"exact lower witnesses, parallel infinity")
    check_cyclic()
    for q,ans in enumerate([1,19,37,523],1):
        assert measured(faces(q,2)) is None
        expected = reference.tripod(q)
        assert expected==ans,(q,expected)
        got = measured(faces(q,3))
        assert got==ans,(q,got)
        print("PASS three faces q",q,"m",got,"two faces infinite")
    print("PASS all",round(time.monotonic()-start,1),"seconds")


if __name__ == "__main__":
    main()

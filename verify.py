#!/usr/bin/env python3
"""Check the #332 targets from source and perform a fresh Lean kernel replay."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess as sp
from tempfile import TemporaryDirectory
import time
from urllib.request import urlopen

ROOT = Path(__file__).resolve().parent
MODULES = """
Criterion Pairs Reduction Borel Diagonal Sparse Results Rise332 Ramp332 Copies332 Thin332
Threshold332 Scheduled332 Frequency332 Harmonic332 Local332 Newton332 Blocks332
Separation332 Certificate332 Reference332 Exclusion332 Witness332 Lacunary332 Transfer332
Double332 Window332 Staircase332 Excursions332 Answer332 Checks332 AuditCore332 Greedy332
Recover332 Stream332 ClockMove332 ClockBlock332 ClockPlan332 ClockThin332 ClockSparse332
ClockBarrier332 ClockVsStair332 Online332 SlotBounds332 Adversary332 Obstruction332
Thinning332 ThinBounds332 Replay332 SharpSplit332 Dichotomy332 Effective332 PowerBase
PowerInterface PowerNode PowerInterval PowerEstimate PowerRounding PowerExclude PowerCross
PowerCrossContinuity PowerLabels PowerLabelsSharp PowerContinuity PowerComplete PowerWave
PowerDensity PowerAP PowerSeparation PowerNormal Colour332 Sync332 PowerMinimum
PowerCritical SelectBase332 SelectPairs332 SelectContinuous332 SelectLower332
SelectUpper332 SelectFinite332 SelectMain332 AuditSelect332 Audit332
""".split()
CORE = """
Criterion Staircase332 Excursions332 Answer332 Checks332 AuditCore332
""".split()
REPORTS = """
mem_iff tails_iff erdos_332 window_open upper continuous_output recurrent_slot
finite_columns multiples gaps_of_multiples reduction continuous_reduction sigma_locus
pulse_continuous pulse_frequent universal sigma_complete sigma_diagonal strict
no_separator no_simple_sufficient not_pi_locus output_interval_bound output_banachZero
exists_sparse_padding natural_iff zero_mem many_of_source budget_closed sparse_universal
sparse_barrier Rise.necessary Rise.sufficient Rise.iff_returns Rise.erdos_332_rise
Rise.ramp_holes Rise.holes_persist Rise.copies_sparse Rise.unbounded_counterexample
Rise.threshold Rise.positive_example Rise.Scheduled.holes Rise.Scheduled.sparse
Rise.Scheduled.counterexample Rise.Scheduled.frequent_counterexample
Rise.Scheduled.frequent_threshold Rise.Scheduled.frequent_positive
Rise.Separation.local_third Rise.Separation.near_square Rise.Separation.short_ap
Rise.Separation.certificate_lower Rise.Separation.concrete_witness
Rise.Separation.circular_lower Rise.Separation.no_overlap Rise.Separation.excluded
Rise.Separation.separated Rise.Packing.Near.range Rise.Packing.Near.unique
Rise.Packing.bits_zero Rise.Packing.bits_le Rise.Packing.shifts_avoid
Rise.Packing.lacunary Rise.Packing.moved_mono Rise.Packing.moved_control
Rise.Packing.moved_returns Rise.Packing.moved_unbounded Rise.Packing.inside
Rise.Packing.recurring_iff Rise.Packing.packing Rise.Packing.arbitrary_packing
Rise.Packing.moved_syndetic Rise.Packing.double_separation Rise.Packing.window_three
Rise.Packing.finite_intersection Rise.Packing.missing_68 Rise.Packing.no_unit_window
necessity sharp_answer Staircase.excursions_of_bound Staircase.of_rising_pairs
Staircase.excursions_iff Staircase.erdos_332_excursions Tests.obstruction
Tests.drop_returns Tests.drop_unbounded Tests.drop_steps Tests.drop_order
Staircase.erdos_332_iff Staircase.squares_iff Staircase.accepts_iff Staircase.recover
Staircase.optimum Staircase.diverges Staircase.stream_accepts Staircase.bounded_stream
Staircase.score_eq_stream Staircase.stream_recover Clock.indistinguishable
Clock.no_decoder Clock.no_muller Clock.same_liminf Clock.no_liminf_decision
Clock.no_liminf_optimum Clock.no_sparse_match Online.online_partition
Online.sharp_partition Online.general Online.optimal_subsets
Thinning.arbitrary_anticipation Thinning.readBit_spec Anticipation.obstruction
Anticipation.known Anticipation.universal_iff Anticipation.sharp_threshold
Anticipation.machine_reads Anticipation.machine_parts Anticipation.effective_iff
Power.encoded Power.continuous_beta Power.non_integral Power.realize Power.spec
Power.threshold Power.always_present Power.avoids Power.power_complete Power.via_endpoints
Power.wave_bound Power.wave_sharp Power.cube_count Power.power_banach Power.late_triples
Power.outside_rise Power.outside_progression Power.wave_avoids Power.separated_wave
Normal.exact_ray Normal.single_query Normal.preserve Normal.normal_form restore blind
paint_bound inherits causal_iff one_pass Sync.synchronized_iff Sync.erdos_332_countable
Power.near_label Power.lower_of_no_smaller Power.near_iff Normal.form_iff
Normal.exact_minimum Normal.escape Rise.Separation.excluded_of_short
Select.fixed_threshold Select.pointwise_iff Select.sparse_iff Select.flexible_iff
Select.selects_iff Select.Scan.readAt_spec Select.Scan.run_correct Select.Scan.run_iff
Select.Scan.run_selects_iff Select.continuous_counterexample Select.no_continuous_selector
Select.unknown_cofinite Select.unknown_gap Power.uniformly_critical
Power.critical_complete
""".split()
CORE_REPORTS = """
mem_iff erdos_332 necessity sharp_answer Staircase.excursions_of_bound
Staircase.of_rising_pairs Staircase.excursions_iff Staircase.erdos_332_excursions
Tests.obstruction Tests.drop_returns Tests.drop_unbounded Tests.drop_steps
Tests.drop_order
""".split()
FCSHA = "dcfa7ca3db5d975578c930a07ceb4fe03eaa857f"
URL = f"https://raw.githubusercontent.com/google-deepmind/formal-conjectures/{FCSHA}/FormalConjectures/ErdosProblems/332.lean"
FC_HASH = "e94aecc3ce051a3caba3e50a1d4496932d2b791b6ac295302daa9d5756f7ea2a"
PINS = dict(line.split() for line in (ROOT / "revisions.txt").read_text().splitlines())
FLAGS = ["lean", "-j1", "-s65520", "-E", "hasSorry", "-DwarningAsError=true", "-Dformat.width=1000000"]

def require(flag, why):
    if not flag:
        raise RuntimeError(why)

def digest(data):
    return hashlib.sha256(data).hexdigest()

def retry(fn):
    for num in range(3):
        try:
            return fn()
        except (OSError, sp.CalledProcessError):
            if num == 2:
                raise
            time.sleep(3 * (num + 1))

def manifest():
    recorded = set()
    for line in (ROOT / "SHA256SUMS").read_text().splitlines():
        h, name = line.split("  ", 1)
        p = ROOT / name
        require(p.is_file() and not p.is_symlink() and ROOT in p.resolve().parents and
                digest(p.read_bytes()) == h and name not in recorded, name)
        recorded.add(name)
    require(recorded == {m + ".lean" for m in MODULES} | {"verify.py", "lean-toolchain",
            "revisions.txt", "README.md", "RISE.md", "FREQUENCY.md", "SEPARATION.md", "PACKING.md", "LICENSE-Formal-Conjectures.txt", ".github/workflows/verify.yml",
            "reference/332.lean.txt", "ALTERNATE.pdf", "ALTERNATE.tex", "POWERS.pdf", "POWERS.tex"}, "Inventory mismatch")

def check_ref(text, fc):
    for token in ("noncomputable def D_A ", "def HasBoundedGaps "):
        require(token in text and token in fc, token)
        stmt = token + fc.split(token, 1)[1].split("\n\n", 1)[0]
        require(text.count(stmt + "\n") == 1, "Definition mismatch " + token)
    sig = "theorem erdos_332 (A : Set ℕ) : erdos_332.answer A → HasBoundedGaps (D_A A) :="
    require(sig in fc and sig in text, "Formal Conjectures signature mismatch")

def sources(online, core=False):
    manifest()
    ref = (ROOT / "reference/332.lean.txt").read_bytes()
    require(digest(ref) == FC_HASH, "Bad reference")
    if online:
        def pull():
            with urlopen(URL, timeout=40) as r:
                return r.read()
        require(retry(pull) == ref, "Different online source")
    fc = ref.decode()
    # Match the entire progression test, including all its definitions.
    marker = "open Filter\n"
    end = "\n/--\nSufficient condition variant of Erdős Problem 332:"
    require(fc.count(marker) == 1 and fc.count(end) == 1, "Unexpected reference boundaries")
    expected = fc[fc.index(marker):fc.index(end)].strip()
    copied = (ROOT / "Reference332.lean").read_text()
    start = "namespace Erdos332.Rise.Separation.Reference\n"
    require(copied.count(start) == 1 and copied.strip().endswith("end Erdos332.Rise.Separation.Reference"),
            "Unexpected namespace")
    def test_matches(text):
        return text.split(start,1)[1].rsplit("end Erdos332.Rise.Separation.Reference",1)[0].strip() == expected
    require(test_matches(copied), "Progression test differs")
    altered = copied.replace("circularGap v B.q H ≤","circularGap v B.q H <")
    require(not test_matches(altered), "Altered progression test accepted")
    criterion = (ROOT / "Criterion.lean").read_text() + "\n" + (ROOT / "Answer332.lean").read_text()
    require("def erdos_332.answer (A : Set ℕ) : Prop :=\n  ∃ C : ℕ, Excursions A C\n" in criterion,
            "The answer predicate has changed")
    check_ref(criterion, fc)
    for a,b in [("Set.Infinite", "Set.Finite"), ("s < z", "s ≤ z"), ("A → HasBounded", "A ↔ HasBounded")]:
        try:
            check_ref(criterion.replace(a,b), fc)
        except RuntimeError:
            continue
        raise RuntimeError("Bad statement accepted " + a)
    imports = set()
    graph = {}
    wanted = CORE if core else MODULES
    for mod in MODULES:
        src = (ROOT / (mod + ".lean")).read_text()
        code = re.sub(r"--[^\n]*", "", re.sub(r"/-.*?-/", "", src, flags=re.S))
        require(not re.search(r"\b(?:sorry|admit|axiom|unsafe|native_decide|run_tac|implemented_by|extern|run_cmd|opaque)\b",code), mod)
        deps = re.findall(r"^import ([\w.]+)$",code,re.M)
        graph[mod] = set()
        for d in deps:
            if d.startswith("Mathlib."):
                if mod in wanted:
                    imports.add(d)
            else:
                require(d in MODULES[:MODULES.index(mod)], "Unlisted dependency " + d)
                graph[mod].add(d)
    used = {"Audit332"}
    for m in reversed(MODULES):
        if m in used:
            used.update(graph[m])
    require(used == set(MODULES), "Disconnected proof")
    short = {"AuditCore332"}
    for m in reversed(MODULES):
        if m in short:
            short.update(graph[m])
    require(short == set(CORE), "Wrong dependency set in short test")
    print("PASS inventory, pinned reference, two verbatim definitions, full progression test, target, four changed reference tests")
    return sorted(imports)

def run(wd,*args):
    return sp.check_output(args,cwd=wd,text=True,stderr=sp.STDOUT).strip()

def checkout(dst, url, sha):
    require(re.fullmatch(r"https://github\.com/[\w.-]+/[\w.-]+/?",url) and
            re.fullmatch(r"[a-f0-9]{40}",sha), "Dependency URL or revision")
    dst.mkdir(parents=True)
    run(dst,"git","init","-q")
    run(dst,"git","remote","add","origin",url)
    retry(lambda:sp.run(["git","fetch","--depth=1","--no-tags","origin",sha],cwd=dst,check=True))
    run(dst,"git","checkout","-q","--detach",sha)
    require(run(dst,"git","rev-parse","HEAD") == sha,"Bad dependency revision")
    print("Pinned", dst.name, sha)

def libraries(work,modules,local):
    require(len(PINS) == 8 and PINS["mathlib"] == "fc4f59e577feb1a4956671bc04ac18aaaf8cd842", "Unexpected pins")
    if local:
        libs = Path(local).resolve()
        require((libs / "revisions.txt").read_bytes() == (ROOT / "revisions.txt").read_bytes(),"Cache revision list")
        require((libs / "complete").is_file() and all((libs / name).is_dir() for name in PINS), "Incomplete cache")
        print("Using existing Mathlib cache at pinned revisions")
        return [libs / name for name in PINS]
    mathlib = work / "mathlib"
    checkout(mathlib,"https://github.com/leanprover-community/mathlib4",PINS["mathlib"])
    require((mathlib/"lean-toolchain").read_text().strip() == (ROOT/"lean-toolchain").read_text().strip(),"Lean version")
    manifest_bytes = (mathlib/"lake-manifest.json").read_bytes()
    require(digest(manifest_bytes) == "11887e45895bc6c521059db7957e78e9fd7aec1884e8c931db4a42be6c1af9b5",
            "Mathlib manifest digest")
    packages = json.loads(manifest_bytes)["packages"]
    expected = {n:r for n,r in PINS.items() if n!="mathlib"}
    # Cli is used by Lake tooling. The local proof does not import it.
    expected["Cli"] = "50810f72af7618bee62fe9800dc26e806c188703"
    require({x["name"]:x["rev"] for x in packages} == expected,"Unexpected dependency")
    dirs = [mathlib]
    for x in packages:
        dest = mathlib/".lake/packages"/x["name"]
        checkout(dest,x["url"],x["rev"])
        dirs.append(dest)
    os.environ["MATHLIB_CACHE_DIR"] = str(work/"cache")
    retry(lambda:sp.run(["lake","exe","cache","get",*modules],cwd=mathlib,check=True))
    for root in dirs:
        rev = PINS["mathlib"] if root == mathlib else expected[root.name]
        require(run(root,"git","rev-parse","HEAD") == rev,"Dependency revision changed")
        require(not run(root,"git","status","--porcelain","--untracked-files=no"),"Dependency changed")
    return [p / ".lake/build/lib/lean" for p in dirs]

# These controls deliberately mutate one type at a time. They test the bridge.
# Failure to type-check is not in general a proof that a replacement is false.
SHORT_CHANGES = [
    ("∀ N, ∃ i ≥ N, y i ≤ x i + C", "True"),
    ("∀ B, ∃ i, x i + B < y i", "True"),
    ("y i < x (i+1)", "True"),
    ("d < z + (C:ℤ)", "d ≤ z + (C:ℤ)"),
    ("¬ HasBoundedGaps (D_A {a", "HasBoundedGaps (D_A {a"),
    ("(∀ i, y (i+1) + x i ≤ x (i+1) + y i + C ∧\n            y i + x (i+1) ≤ x i + y (i+1) + C) ∧", "True ∧"),
]
FULL_CHANGES = [
    ("a < b", "a ≤ b"),
    ("n + M", "n + 2*M"),
    ("x (m,n) = true", "x (m,n) = false"),
    ("⊆ {0}", "= ∅"),
    ("f (a (i+1) - a i)", "f (a (i+1) - a i + 1)"),
    ("ncard * g N", "ncard * (g N + 1)"),
    ("¬ Reference.sufficientCondition", "Reference.sufficientCondition"),
    ("¬ Separation.Reference.sufficientCondition", "Separation.Reference.sufficientCondition"),
    ("d < z+3 := window_three z", "d < z+1 := window_three z"),
    ("(68 : ℤ) ∉ D_A", "(68 : ℤ) ∈ D_A"),
    ("∀ v, ∃ n ∈ A, paint C A n = v) ↔", "∃ v, ∃ n ∈ A, paint C A n = v) ↔"),
    ("g n ≤ C) ↔ Excursions A C", "g n < C) ↔ Excursions A C"),
    ("Sync.Walk w C ∧ Sync.Positions A w g x", "Sync.Walk w (C+1) ∧ Sync.Positions A w g x"),
    ("¬ Bound (Power.family k u) 1", "Bound (Power.family k u) 1"),
    ("< C + ε) ↔", "≤ C + ε) ↔"),
    ("h a v)) = D_A (ones a)", "h a v)) = ∅"),
    ("j ≤ n+h n, a j = b j","j < n+h n, a j = b j"),
    ("¬ ∃ f : Select.Domain","∃ f : Select.Domain"),
]

def reports_ok(t,names):
    expect = []
    for name in names:
        axioms = "propext, Classical.choice, Quot.sound"
        if name in {"gaps_of_multiples","Tests.drop_unbounded","Anticipation.machine_reads"}:
            axioms = "propext, Quot.sound"
        expect.append(f"'Erdos332.{name}' depends on axioms: [{axioms}]")
    return t.strip().splitlines() == expect

def mutate(wd,mod,lit):
    raw = (wd/(mod+".lean")).read_text().split("#print axioms",1)[0]
    for i,(before,after) in enumerate(lit,1):
        require(raw.count(before)==1, "Changed target missing or ambiguous")
        (wd/"Altered.lean").write_text(raw.replace(before,after))
        test=sp.run([*FLAGS,"Altered.lean"],cwd=wd,text=True,stdout=sp.PIPE,stderr=sp.STDOUT)
        app = mod == "Audit332" and i in (3,6)
        diagnostic = "error: Application type mismatch" if app else "error: Type mismatch"
        if test.returncode!=1 or test.stdout.count("error:")!=1 or diagnostic not in test.stdout:
            print(test.stdout)
            raise RuntimeError("Unexpected control result " + mod + " " + str(i))
        print("PASS altered target",mod,i,repr(before),"->",repr(after),"rejected by type mismatch")

def proof(wd,libs,core):
    wd.mkdir()
    os.environ["LEAN_PATH"] = os.pathsep.join(map(str,[wd,*libs]))
    jobs = CORE if core else MODULES
    print("Sequential compilation of",len(jobs),"modules")
    for mod in jobs:
        shutil.copyfile(ROOT/(mod+".lean"),wd/(mod+".lean"))
        start = time.monotonic()
        result = sp.run([*FLAGS,"-o",mod+".olean",mod+".lean"],cwd=wd,stdout=sp.PIPE,stderr=sp.STDOUT,text=True)
        if result.stdout:
            print(result.stdout)
        require(not result.returncode, "Build error in " + mod)
        print("PASS source", mod, round(time.monotonic()-start,1), "s")
        if mod in ("Audit332","AuditCore332"):
            names = REPORTS if mod == "Audit332" else CORE_REPORTS
            require(reports_ok(result.stdout,names) and not reports_ok("",names)
                    and not reports_ok(result.stdout.replace("propext","sorryAx",1),names),
                    "Axiom audit failure " + mod)
            print("PASS",len(names),"axiom reports plus two negative controls at",mod)
    mutate(wd,"AuditCore332",SHORT_CHANGES)
    if not core:
        mutate(wd,"Audit332",FULL_CHANGES)
    sp.run(["leanchecker","--fresh","-v",jobs[-1]],cwd=wd,check=True)
    print("PASS kernel replay of",jobs[-1],"and its transitive dependencies")

def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--local-cache", type=Path, help="Prebuilt offline cache layout described in README")
    parser.add_argument("--sources-only",action="store_true",help="Offline source and reference controls only")
    parser.add_argument("--core", action="store_true", help="Only the main iff, its exact bound and counterexamples")
    opt=parser.parse_args()
    modules=sources(not opt.local_cache and not opt.sources_only, opt.core)
    if opt.sources_only:
        return
    os.environ.update(LEAN_NUM_THREADS="1", OMP_NUM_THREADS="1")
    require("611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9" in run(ROOT,"lean","--version"),"Wrong Lean")
    with TemporaryDirectory(prefix="proof332-") as tmp:
        work=Path(tmp)
        proof(work/"fresh",libraries(work,modules,opt.local_cache),opt.core)

if __name__=="__main__":
    main()

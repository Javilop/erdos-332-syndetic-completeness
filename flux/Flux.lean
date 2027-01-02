import Criterion
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Finset.Interval
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Probability.BorelCantelli
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.Baire.Lemmas
import Mathlib.Topology.Instances.Real.Lemmas

/-! Component losses and robustness under arbitrary edits.
Prerequisites from RETURNS are reproduced below for an independent build.
The source definitions use exactly the same clocks, open intervals and radii. -/



/-! Two observations of a torus orbit, at a sparse clock and at
ordinary times. No condition on the differences occurs in the model. -/
namespace Erdos332.Returns
set_option autoImplicit false
noncomputable section

def Near (x y r : ℝ) : Prop := ∃ k : ℤ, |x - k - y| < r
def Primary (q : ℕ → ℕ) (ρ : ℕ → ℝ) (α : ℝ) (j : ℕ) : Prop :=
  Near (α * q j) 0 (ρ j) ∧ Near (α * (q j : ℝ)^2) 0 (ρ j)
def Regular (q : ℕ → ℕ) (ρ : ℕ → ℝ) (α β : ℝ) (n : ℕ) : Prop :=
  q 0 ≤ n ∧ (∀ j, q j ≤ n → Near (β*n) 0 (ρ j)) ∧ Near (α*(n:ℝ)^2) (1/2) (1/16)
def Sample (q : ℕ → ℕ) (ρ : ℕ → ℝ) (α β : ℝ) (h : ℕ) : Set ℕ :=
  {n | (∃ j, Primary q ρ α j ∧ (n = q j ∨ n = q j + h)) ∨ Regular q ρ α β n}

end
end Erdos332.Returns

namespace Erdos332.Returns
open Set Filter Topology
set_option autoImplicit false
def Clock (q : ℕ → ℕ) : Prop :=
  StrictMono q ∧ ∀ d : ℕ, ∀ᶠ j in atTop, q j + d < q (j+1)

def Radii (ρ : ℕ → ℝ) : Prop :=
  (∀ j, 0 < ρ j) ∧ Antitone ρ ∧ Tendsto ρ atTop (𝓝 0)

def Aperiodic (β : ℝ) : Prop := ∀ d : ℕ, 0 < d → ∀ m : ℤ, β*d ≠ m
def Far (S : Set ℕ) : Prop :=
  ∀ L : ℕ, ∃ N : ℕ, ∀ x ∈ S, ∀ y ∈ S, N ≤ x → x < y → x+L < y

theorem away {x : ℝ} (p : ∀ m : ℤ, x ≠ m) :
    ∃ r : ℝ, 0 < r ∧ ∀ m : ℤ, r ≤ |x-m| := by
  let k := ⌊x⌋
  have a : (k:ℝ) < x := lt_of_le_of_ne (Int.floor_le _) (Ne.symm (p k))
  have b : x < (k:ℝ)+1 := Int.lt_floor_add_one _
  refine ⟨min (x-k) (k+1-x),lt_min (by linarith) (by linarith),?_⟩
  intro m
  rcases le_or_gt m k with l|l
  · have g : (m:ℝ) ≤ k := by exact_mod_cast l
    exact (min_le_left _ _).trans ((sub_le_sub_left g x).trans (le_abs_self _))
  · have g : (k:ℝ)+1 ≤ m := by exact_mod_cast (show k+1 ≤ m by omega)
    exact (min_le_right _ _).trans (by linarith [neg_le_abs (x-m)])

variable {q : ℕ → ℕ} {ρ : ℕ → ℝ} {α β : ℝ}

theorem clock_far (c : Clock q) : Far (range q) := by
  intro L
  obtain ⟨j,m⟩ := eventually_atTop.mp (c.2 L)
  refine ⟨q j,?_⟩
  rintro _ ⟨i,rfl⟩ _ ⟨k,rfl⟩ e f
  have t := c.1.le_iff_le.mp e
  have u := c.1.lt_iff_lt.mp f
  exact (m i t).trans_le (c.1.monotone (show i+1 ≤ k by omega))

def Arc (α : ℝ) : Set ℤ := {d | Near (α*(d:ℝ)^2) (1/2) (1/16)}
end Erdos332.Returns
/-! A certificate for arbitrary starting phase and slope.
All inequalities on the certificates themselves are integral. -/
namespace Erdos332.Returns
set_option autoImplicit false
noncomputable section

def Band (a : ℝ) : Prop := 1/500 ≤ a ∧ a ≤ 1/499
def Slab (x : ℝ) (l u : ℤ) := (l:ℝ) ≤ 1000000*x ∧ 1000000*x ≤ u

def cap (l u m : ℤ) : ℤ := (if 0 ≤ m then u else l) * m

theorem cap_bound {l u m : ℤ} {x : ℝ} (p : (l:ℝ) ≤ x) (q : x ≤ u) :
    x * m ≤ (cap l u m : ℝ) := by
  unfold cap
  split
  · push_cast
    exact mul_le_mul_of_nonneg_right q (show (0:ℝ) ≤ m by exact_mod_cast ‹0 ≤ m›)
  · push_cast
    exact mul_le_mul_of_nonpos_right p (by exact_mod_cast (not_le.mp ‹¬ 0 ≤ m›).le)

def dom (l u m n : ℤ) := 499 * cap l u m + cap 998000 1000000 n

theorem dom_bound {a b : ℝ} {l u : ℤ} (ha : Band a) (hb : Slab b l u) (m n : ℤ) :
    499000000 * (b*m + a*n) ≤ (dom l u m n:ℝ) := by
  have v := cap_bound (m:=m) hb.1 hb.2
  have w := cap_bound (x:=499000000*a) (m:=n) (l:=998000) (u:=1000000)
    (by push_cast; linarith [ha.1]) (by push_cast; linarith [ha.2])
  unfold dom
  push_cast
  linarith only [v,w]

def angleAt (a b x : ℝ) (i : ℤ) := x + b*i + a*(i:ℝ)^2
def close (a b x : ℝ) (K : ℤ → ℤ) :=
  ∀ i : ℤ, -23 ≤ i → i ≤ 23 → |angleAt a b x i - K i| ≤ 7/16

def Edge (l u i j w : ℤ) : Bool :=
  decide (-23 ≤ i ∧ i ≤ 23 ∧ -23 ≤ j ∧ j ≤ 23 ∧
    dom l u (j-i) (j^2-i^2) + 436625000 < 499000000 * (w+1))

variable {a b x : ℝ} {K : ℤ → ℤ} {l u i j w : ℤ}

theorem inequality (ha : Band a) (hb : Slab b l u) (h : close a b x K)
    (e : Edge l u i j w = true) : K j - K i ≤ w := by
  obtain ⟨hl,hu,jl,ju,t⟩ := of_decide_eq_true e
  have z : ((dom l u (j-i) (j^2-i^2)):ℝ) + 436625000 < 499000000 * ((w:ℝ)+1) := by
    exact_mod_cast t
  have s := dom_bound ha hb (j-i) (j^2-i^2)
  have f := (abs_le.mp (h i hl hu)).2
  have g := (abs_le.mp (h j jl ju)).1
  unfold angleAt at f g
  push_cast at s
  have v : (K j:ℝ) - K i < (w:ℝ)+1 := by linarith only [f,g,s,z]
  have r : K j - K i < w+1 := by exact_mod_cast v
  omega

def pathOK (l u start : ℤ) : ℤ → ℤ → List (ℤ × ℤ) → Bool
  | i,c,[] => decide (i = start ∧ c < 0)
  | i,c,(j,w)::xs => Edge l u i j w && pathOK l u start j (c+w) xs

theorem impossible (ha : Band a) (hb : Slab b l u) (h : close a b x K)
    (start i c : ℤ) (xs : List (ℤ × ℤ)) (r : K i - K start ≤ c)
    (e : pathOK l u start i c xs = true) : False := by
  induction xs generalizing i c with
  | nil =>
    simp [pathOK] at e
    obtain ⟨rfl,_⟩ := e
    omega
  | cons z xs ih =>
    obtain ⟨j,w⟩ := z
    rw [pathOK,Bool.and_eq_true] at e
    have := inequality ha hb h e.1
    exact ih j (c+w) (by omega) e.2

abbrev Strip := ℤ × ℤ × List (ℤ × ℤ)

def coverOK (top : ℤ) : ℤ → List Strip → Bool
  | l, [] => decide (top = l)
  | l, (u,start,xs)::cs => pathOK l u start start 0 xs && coverOK top u cs

def Excludes (l u : ℤ) : Prop :=
  ∀ (a b x : ℝ) (K : ℤ → ℤ), Band a → Slab b l u → close a b x K → False

theorem checked (l u : ℤ) (cs : List Strip) (step : l < u)
    (good : coverOK u l cs = true) : Excludes l u := by
  intro a b x K ha hb h
  have aux : ∀ (cuts : List Strip) (m : ℤ), coverOK u m cuts = true →
      (m:ℝ) ≤ 1000000*b → m ≠ u → False := by
    intro cuts
    induction cuts with
    | nil =>
      intro m g _ ne
      simp [coverOK] at g
      exact ne g.symm
    | cons part cs ih =>
      intro m g le _
      obtain ⟨v,start,xs⟩ := part
      rw [coverOK,Bool.and_eq_true] at g
      rcases le_or_gt (1000000*b) (v:ℝ) with p|p
      · exact False.elim (impossible ha (show Slab b m v from ⟨le,p⟩) h start start 0 xs (by omega) g.1)
      · have : (v:ℝ) < u := lt_of_lt_of_le p hb.2
        have ne : v ≠ u := by exact_mod_cast this.ne
        exact ih v g.2 p.le ne
  exact aux cs l good hb.1 step.ne

theorem Excludes.glue {m : ℤ} (g : Excludes l m) (t : Excludes m u) : Excludes l u := by
  intro a b x K ha hb h
  rcases le_total (1000000*b) (m:ℝ) with le|le
  · exact g a b x K ha ⟨hb.1,le⟩ h
  exact t a b x K ha ⟨le,hb.2⟩ h

end
end Erdos332.Returns

/-! Contradiction chains for the 47-position bound. Reproduce from
cycles.json with mk_cycles.py. Only the Lean kernel checks are trusted. -/
namespace Erdos332.Returns
set_option autoImplicit false
set_option maxHeartbeats 800000

private theorem cover0 : Excludes 0 174999 := by
  exact checked _ _ [
    (42835,13,[(14,0),(15,0),(16,0),(17,0),(18,0),(19,0),(20,0),(21,0),(1,-1),(3,0),(5,0),(6,0),(7,0),(8,0),(9,0),(10,0),(11,0),(12,0),(13,0)]),
    (82915,-1,[(0,0),(1,0),(2,0),(3,0),(4,0),(5,0),(6,0),(7,0),(8,0),(9,0),(10,0),(11,0),(-5,-1),(-4,0),(-3,0),(-2,0),(-1,0)]),
    (122995,-11,[(-10,0),(-9,0),(-8,0),(-7,0),(-6,0),(-5,0),(-4,0),(-3,0),(-2,0),(-1,0),(0,0),(1,0),(-15,-1),(-14,0),(-13,0),(-12,0),(-11,0)]),
    (158999,-9,[(-8,0),(-22,-1),(-21,0),(-20,0),(-19,0),(-18,0),(-17,0),(-16,0),(-15,0),(-14,0),(-13,0),(-12,0),(-11,0),(-10,0),(-9,0)]),
    (174999,-14,[(-13,0),(-12,0),(-22,-1),(-21,0),(-20,0),(-19,0),(-18,0),(-17,0),(-16,0),(-15,0),(-14,0)])] (by decide) (by decide +kernel)

private theorem cover1 : Excludes 174999 203406 := by
  exact checked _ _ [
    (187398,13,[(4,-2),(-1,-1),(-14,-2),(-23,-1),(-22,0),(-21,0),(-20,0),(-19,0),(-18,0),(-17,0),(-16,0),(-8,1),(-15,-1),(17,6),(13,-1)]),
    (191406,16,[(20,1),(-15,-7),(-23,-1),(-22,0),(-21,0),(-20,0),(-19,0),(-18,0),(-17,0),(-9,1),(-16,-1),(16,6)]),
    (195406,-10,[(-17,-1),(15,6),(19,1),(23,1),(-15,-8),(-2,2),(8,2),(-22,-5),(-21,0),(-20,0),(-19,0),(-18,0),(-10,1)]),
    (199406,-3,[(7,2),(-23,-5),(-22,0),(-21,0),(-20,0),(-19,0),(-11,1),(-18,-1),(14,6),(18,1),(22,1),(-16,-8),(-3,2)]),
    (203406,-12,[(-19,-1),(13,6),(17,1),(21,1),(-17,-8),(-4,2),(6,2),(-9,-3),(-3,1),(7,2),(-22,-5),(-21,0),(-20,0),(-12,1)])] (by decide) (by decide +kernel)

private theorem cover2 : Excludes 203406 229423 := by
  exact checked _ _ [
    (207406,16,[(20,1),(-18,-8),(-5,2),(5,2),(-10,-3),(-4,1),(6,2),(-23,-5),(-22,0),(-21,0),(-13,1),(-20,-1),(12,6),(16,1)]),
    (211406,-5,[(5,2),(1,-1),(10,2),(14,1),(18,1),(-14,-7),(-21,-1),(11,6),(15,1),(19,1),(-19,-8),(-6,2),(4,2),(-11,-3),(-5,1)]),
    (215406,13,[(17,1),(-15,-7),(-22,-1),(10,6),(14,1),(18,1),(-20,-8),(-7,2),(3,2),(-12,-3),(-6,1),(4,2),(0,-1),(9,2),(13,1)]),
    (221740,23,[(5,-5),(1,-1),(17,4),(-21,-8),(-14,1),(-8,1),(2,2),(-13,-3),(-2,2),(3,1),(-1,-1),(8,2),(12,1),(16,1),(23,2)]),
    (229423,0,[(-15,-3),(-4,2),(1,1),(13,3),(20,2),(-3,-6),(6,2),(10,1),(14,1),(21,2),(7,-4),(11,1),(-1,-3),(15,4),(22,2),(-23,-10),(-10,2),(0,2)])] (by decide) (by decide +kernel)

private theorem cover3 : Excludes 229423 265812 := by
  exact checked _ _ [
    (233764,13,[(20,2),(-7,-7),(-2,1),(14,4),(-11,-6),(-16,-1),(-5,2),(0,1),(12,3),(19,2),(-14,-8),(1,3),(9,2),(13,1)]),
    (241780,-2,[(10,3),(17,2),(-6,-6),(3,2),(7,1),(11,1),(18,2),(4,-4),(8,1),(-4,-3),(12,4),(22,3),(5,-5),(16,3),(13,-1),(-7,-5),(-2,1)]),
    (249796,20,[(3,-5),(14,3),(11,-1),(-9,-5),(-4,1),(8,3),(15,2),(-8,-6),(1,2),(5,1),(9,1),(16,2),(2,-4),(6,1),(-6,-3),(10,4),(20,3)]),
    (257812,13,[(-10,-6),(-1,2),(3,1),(7,1),(14,2),(0,-4),(4,1),(-8,-3),(8,4),(18,3),(1,-5),(12,3),(9,-1),(-11,-5),(-6,1),(6,3),(13,2)]),
    (265812,-8,[(4,3),(11,2),(-12,-6),(-3,2),(1,1),(5,1),(12,2),(-2,-4),(2,1),(-10,-3),(6,4),(16,3),(-1,-5),(10,3),(7,-1),(-13,-5),(-8,1)])] (by decide) (by decide +kernel)

private theorem cover4 : Excludes 265812 305812 := by
  exact checked _ _ [
    (273812,17,[(23,2),(8,-5),(5,-1),(-15,-5),(-10,1),(2,3),(9,2),(-14,-6),(-5,2),(-1,1),(3,1),(10,2),(-4,-4),(0,1),(-12,-3),(4,4),(17,4)]),
    (281812,1,[(8,2),(20,4),(23,1),(-10,-10),(-14,-1),(2,4),(15,4),(21,2),(6,-5),(3,-1),(-17,-5),(-12,1),(0,3),(7,2),(-16,-6),(-7,2),(-3,1),(1,1)]),
    (289812,-19,[(-14,1),(-2,3),(5,2),(-18,-6),(-9,2),(-5,1),(-1,1),(6,2),(18,4),(21,1),(-12,-10),(-16,-1),(0,4),(13,4),(19,2),(22,1),(1,-7),(-19,-5)]),
    (297812,-14,[(-18,-1),(-2,4),(11,4),(17,2),(20,1),(-1,-7),(-21,-5),(-16,1),(-4,3),(3,2),(-20,-6),(-11,2),(-7,1),(-3,1),(4,2),(16,4),(19,1),(-14,-10)]),
    (305812,-9,[(-5,1),(2,2),(14,4),(17,1),(-16,-10),(-20,-1),(-4,4),(9,4),(15,2),(18,1),(-3,-7),(-23,-5),(-18,1),(-6,3),(1,2),(-22,-6),(-13,2),(-9,1)])] (by decide) (by decide +kernel)

private theorem cover5 : Excludes 305812 350217 := by
  exact checked _ _ [
    (314472,-4,[(-11,-2),(-7,1),(0,2),(12,4),(15,1),(23,3),(18,-2),(10,-3),(13,1),(16,1),(-5,-7),(-12,-2),(-8,1),(-1,2),(-4,-1)]),
    (322488,14,[(-7,-7),(-14,-2),(-10,1),(-3,2),(-6,-1),(-13,-2),(-9,1),(-2,2),(10,4),(13,1),(21,3),(16,-2),(8,-3),(11,1),(14,1)]),
    (330504,-5,[(10,5),(18,3),(23,2),(-19,-14),(-15,1),(-11,1),(-4,2),(8,4),(11,1),(19,3),(14,-2),(6,-3),(9,1),(12,1),(-9,-7),(-16,-2),(-12,1),(-5,2)]),
    (338520,8,[(16,3),(21,2),(-21,-14),(-17,1),(-13,1),(-6,2),(6,4),(9,1),(17,3),(22,2),(4,-7),(7,1),(10,1),(-11,-7),(-18,-2),(-14,1),(-7,2),(8,5)]),
    (350217,-16,[(-9,2),(3,4),(6,1),(14,3),(9,-2),(-2,-4),(1,1),(4,1),(7,1),(22,6),(15,-3),(20,2),(2,-7),(5,1),(-10,-5),(-13,-1),(-20,-2),(-16,1)])] (by decide) (by decide +kernel)

private theorem cover6 : Excludes 350217 394305 := by
  exact checked _ _ [
    (362241,16,[(23,3),(21,-1),(1,-8),(4,1),(19,6),(12,-3),(17,2),(-1,-7),(2,1),(-13,-5),(-16,-1),(-23,-2),(-19,1),(-12,2),(0,4),(3,1),(11,3),(16,2)]),
    (370257,22,[(20,-1),(18,-1),(-2,-8),(1,1),(9,3),(14,2),(-4,-7),(-1,1),(2,1),(17,6),(10,-3),(15,2),(22,3)]),
    (378273,20,[(18,-1),(16,-1),(-4,-8),(-1,1),(7,3),(12,2),(-6,-7),(-3,1),(0,1),(15,6),(3,-5),(13,4),(20,3)]),
    (386289,18,[(16,-1),(14,-1),(-6,-8),(-3,1),(5,3),(10,2),(-8,-7),(-5,1),(-2,1),(13,6),(22,4),(11,-5),(18,3)]),
    (394305,16,[(14,-1),(12,-1),(-8,-8),(-5,1),(3,3),(8,2),(-10,-7),(-7,1),(-4,1),(11,6),(20,4),(9,-5),(16,3)])] (by decide) (by decide +kernel)

private theorem cover7 : Excludes 394305 434333 := by
  exact checked _ _ [
    (402321,14,[(12,-1),(10,-1),(-10,-8),(-7,1),(1,3),(6,2),(-12,-7),(-9,1),(-6,1),(9,6),(18,4),(7,-5),(14,3)]),
    (410333,12,[(10,-1),(8,-1),(-12,-8),(-9,1),(-1,3),(4,2),(-14,-7),(-11,1),(-8,1),(7,6),(16,4),(5,-5),(12,3)]),
    (418333,10,[(8,-1),(6,-1),(-14,-8),(-11,1),(-3,3),(2,2),(-16,-7),(-13,1),(-10,1),(5,6),(14,4),(3,-5),(10,3)]),
    (426333,8,[(6,-1),(4,-1),(-16,-8),(-13,1),(-5,3),(0,2),(-18,-7),(-15,1),(-12,1),(3,6),(12,4),(1,-5),(8,3)]),
    (434333,6,[(4,-1),(2,-1),(-18,-8),(-15,1),(-7,3),(-2,2),(-20,-7),(-17,1),(-14,1),(1,6),(10,4),(-1,-5),(6,3)])] (by decide) (by decide +kernel)

private theorem cover8 : Excludes 434333 474323 := by
  exact checked _ _ [
    (442333,4,[(2,-1),(0,-1),(-20,-8),(-17,1),(-9,3),(-4,2),(-22,-7),(-19,1),(-16,1),(-1,6),(8,4),(-3,-5),(4,3)]),
    (450333,21,[(23,1),(-19,-19),(-11,3),(-6,2),(1,3),(-1,-1),(-21,-8),(-18,1),(-3,6),(6,4),(-5,-5),(2,3),(0,-1),(-2,-1),(9,5),(17,4),(21,2)]),
    (458333,19,[(21,1),(23,1),(-8,-15),(-1,3),(-3,-1),(-23,-8),(-20,1),(-5,6),(4,4),(20,8),(22,1),(0,-11),(-2,-1),(-4,-1),(7,5),(15,4),(19,2)]),
    (466333,13,[(17,2),(19,1),(21,1),(23,1),(-3,-13),(-5,-1),(-17,-5),(-22,-2),(-7,6),(2,4),(18,8),(20,1),(-2,-11),(-4,-1),(-6,-1),(5,5),(13,4)]),
    (474323,19,[(21,1),(23,1),(12,-6),(16,2),(18,1),(20,1),(22,1),(-6,-14),(-8,-1),(3,5),(15,6),(17,1),(19,1)])] (by decide) (by decide +kernel)

private theorem cover9 : Excludes 474323 500000 := by
  exact checked _ _ [
    (482339,17,[(19,1),(21,1),(10,-6),(14,2),(16,1),(18,1),(20,1),(-8,-14),(-10,-1),(1,5),(13,6),(15,1),(17,1)]),
    (490355,15,[(17,1),(19,1),(8,-6),(12,2),(14,1),(16,1),(18,1),(-10,-14),(-12,-1),(-1,5),(11,6),(13,1),(15,1)]),
    (498371,15,[(17,1),(6,-6),(10,2),(12,1),(14,1),(16,1),(-12,-14),(-14,-1),(-3,5),(9,6),(11,1),(13,1),(15,1)]),
    (500000,14,[(16,1),(-23,-19),(-18,2),(-11,3),(13,12),(15,1),(-22,-18),(-17,2),(-10,3),(12,11),(14,1)])] (by decide) (by decide +kernel)

theorem upper_checked : Excludes 0 500000 :=
  cover0.glue cover1 |>.glue cover2 |>.glue cover3 |>.glue cover4 |>.glue cover5 |>.glue cover6 |>.glue cover7 |>.glue cover8 |>.glue cover9

end Erdos332.Returns

namespace Erdos332.Returns
open Set Filter
set_option autoImplicit false

theorem avoid_midpoint {y : ℝ} (n : ¬ Near y (1/2) (1/16)) :
    |y - (⌊y+1/2⌋:ℝ)| ≤ 7/16 := by
  let k := ⌊y+1/2⌋
  have a : (k:ℝ) ≤ y+1/2 := Int.floor_le _
  have b : y+1/2 < (k:ℝ)+1 := Int.lt_floor_add_one _
  change |y - (k:ℝ)| ≤ 7/16
  rw [abs_le]
  constructor
  · by_contra! h
    apply n
    refine ⟨k-1,?_⟩
    push_cast; rw [abs_lt]; constructor <;> linarith
  · by_contra! h
    apply n
    exact ⟨k,abs_lt.mpr ⟨by linarith, by linarith⟩⟩

theorem enters {a b : ℝ} (ha : Band a) (hb : Slab b 0 500000) (x : ℝ) :
    ∃ i : ℤ, -23 ≤ i ∧ i ≤ 23 ∧ Near (angleAt a b x i) (1/2) (1/16) := by
  by_contra! e
  apply upper_checked a b x (fun i => ⌊angleAt a b x i + 1/2⌋) ha hb
  intro i lo hi
  exact avoid_midpoint (e i lo hi)

theorem signed_slope {a : ℝ} (ha : Band a) (b x : ℝ) :
    ∃ i : ℤ, -23 ≤ i ∧ i ≤ 23 ∧ Near (angleAt a b x i) (1/2) (1/16) := by
  let k := ⌊b+1/2⌋
  have l : (k:ℝ) ≤ b+1/2 := Int.floor_le _
  have u : b+1/2 < (k:ℝ)+1 := Int.lt_floor_add_one _
  rcases le_total (k:ℝ) b with p|p
  · have hb : Slab (b-k) 0 500000 := by
      unfold Slab; push_cast; constructor <;> linarith
    obtain ⟨i,r,s,m,h⟩ := enters ha hb x
    refine ⟨i,r,s,m+k*i,?_⟩
    rw [show angleAt a b x i-((m+k*i:ℤ):ℝ)-1/2 =
      angleAt a (b-k) x i-m-1/2 by unfold angleAt; push_cast; ring]
    exact h
  · have hb : Slab (k-b) 0 500000 := by
      unfold Slab; push_cast; constructor <;> linarith
    obtain ⟨i,r,s,m,h⟩ := enters ha hb x
    refine ⟨-i,by omega,by omega,m-k*i,?_⟩
    rw [show angleAt a b x (-i)-((m-k*i:ℤ):ℝ)-1/2 =
      angleAt a (k-b) x i-m-1/2 by unfold angleAt; push_cast; ring]
    exact h

theorem forty_seven {a : ℝ} (ha : Band a) (z : ℤ) :
    ∃ d ∈ Arc a, z ≤ d ∧ d < z+47 := by
  let n := z + 23
  obtain ⟨i,l,u,w⟩ := signed_slope ha (2*a*n) (a*(n:ℝ)^2)
  refine ⟨n+i,?_,by dsimp [n]; omega,by dsimp [n]; omega⟩
  change Near (a*((n+i:ℤ):ℝ)^2) _ _
  rw [show a*((n+i:ℤ):ℝ)^2 = angleAt a (2*a*n) (a*(n:ℝ)^2) i by
    unfold angleAt; push_cast; ring]
  exact w

end Erdos332.Returns

/-! ## Energy -/

/-! A finite statistic of an unordered list of nonnegative measurements.
The margin is needed even when all individual measurements are positive. -/
namespace Erdos332.Flux
open Finset
set_option autoImplicit false

def mass (f : ℕ → ℕ) (H : ℕ) := ∑ i ∈ range H, f i
def energy (f : ℕ → ℕ) (H : ℕ) := ∑ i ∈ range H, (f i)^2
def clip (x : ℕ → ℕ) (b : ℕ) (i : ℕ) := min b (x i)

/-- The input below is just a vector. It has no topology or order on the labels. -/
def Dispersed (f : ℕ → ℕ) (H m k : ℕ) : Prop :=
  (H-m)*energy f H + 2*k*m*mass f H < (mass f H)^2

variable {H m k b : ℕ} {f x : ℕ → ℕ} {U : Finset ℕ}

theorem cauchy (f : ℕ → ℕ) (s : Finset ℕ) :
    (∑ i ∈ s, f i)^2 ≤ s.card * ∑ i ∈ s, (f i)^2 := by
  simpa using sum_mul_sq_le_sq_mul_sq s (fun _ => (1:ℕ)) f

theorem Dispersed.large (h : Dispersed f H m k) (s : U ⊆ range H) (n : U.card=m) :
    ∃ i ∈ U, k < f i := by
  by_contra! no
  let T := range H \ U
  let t := ∑ i ∈ T, f i
  let u := ∑ i ∈ U, f i
  have E : t^2 ≤ (H-m)*energy f H := by
    have d : T.card = H-m := by rw [card_sdiff_of_subset s,card_range,n]
    apply (cauchy f T).trans
    rw [d]
    exact Nat.mul_le_mul_left _ (sum_le_sum_of_subset_of_nonneg sdiff_subset
      (fun _ _ _ => Nat.zero_le _))
  have D : u ≤ m*k := by
    simpa [n] using sum_le_card_nsmul U f k no
  have V : t+u=mass f H := sum_sdiff s
  have v : (t+u)^2 ≤ t^2 + 2*u*(t+u) := by nlinarith
  have d : 2*u*(t+u) ≤ 2*k*m*(t+u) :=
    Nat.mul_le_mul_right _ (by rw [mul_assoc,mul_comm k]; exact Nat.mul_le_mul_left 2 D)
  unfold Dispersed at h
  rw [← V] at h
  exact (not_lt_of_ge (v.trans (Nat.add_le_add E d))) h

theorem sufficient_mass (bound : ∀ i < H, f i ≤ b)
    (margin : (H-m)*b+2*k*m < mass f H) : Dispersed f H m k := by
  have E : energy f H ≤ b * mass f H := by
    unfold energy mass
    rw [mul_sum]
    exact sum_le_sum fun i hi => by
      rw [pow_two]
      exact Nat.mul_le_mul_right _ (bound i (mem_range.mp hi))
  have pos : 0 < mass f H := by omega
  unfold Dispersed
  apply lt_of_le_of_lt (Nat.add_le_add_right (Nat.mul_le_mul_left (H-m) E) _)
  rw [← mul_assoc,← add_mul,pow_two]
  exact Nat.mul_lt_mul_of_pos_right margin pos

theorem clip_mass (x : ℕ → ℕ) (H b : ℕ) :
    mass (clip x b) H + (∑ i ∈ range H, (b-x i)) = H*b := by
  unfold mass
  rw [← sum_add_distrib]
  calc
    _ = ∑ _i ∈ range H,b := sum_congr rfl fun i _ => by unfold clip; omega
    _ = _ := by simp

theorem of_shortfall (hm : m ≤ H)
    (short : (∑ i ∈ range H, (b-x i)) + 2*k*m < m*b) :
    Dispersed (clip x b) H m k := by
  apply sufficient_mass (f:=clip x b) (b:=b) (fun _ _ => min_le_left _ _)
  have := clip_mass x H b
  have e : (H-m)*b+m*b=H*b := by rw [← add_mul,Nat.sub_add_cancel hm]
  omega

end Erdos332.Flux

/-! ## Boundary -/

/-! An observable of a finite binary word. For radius t replace every one by
the real interval [x,x+t], on the doubled integer grid so adjacent points
at radius zero stay separate. Count the connected components. -/
namespace Erdos332.Flux
open Finset
set_option autoImplicit false
noncomputable section

def paint (S : Finset ℕ) (t : ℕ) := S.biUnion fun x => Icc (2*x) (2*(x+t))
def boundary (S : Finset ℕ) := S.filter fun x => x+1 ∉ S
def components (S : Finset ℕ) (t : ℕ) := (boundary (paint S t)).card
def ends (S : Finset ℕ) (t : ℕ) :=
  S.filter fun x => ∀ y ∈ S, x < y → x+t < y

def losses (S : Finset ℕ) (s L i : ℕ) := ends S (s+i*L) \ ends S (s+(i+1)*L)
def profile (S : Finset ℕ) (s L i : ℕ) :=
  components S (s+i*L) - components S (s+(i+1)*L)

variable {S : Finset ℕ} {t u x y i j s L k : ℕ}

theorem in_paint : x ∈ paint S t ↔ ∃ z ∈ S, 2*z ≤ x ∧ x ≤ 2*(z+t) := by
  simp [paint]

theorem in_ends : x ∈ ends S t ↔ x ∈ S ∧ ∀ y ∈ S, x < y → x+t < y := by
  exact mem_filter

theorem boundary_eq (S : Finset ℕ) (t : ℕ) :
    boundary (paint S t) = (ends S t).image fun x => 2*(x+t) := by
  ext x
  rw [boundary,mem_filter,mem_image]
  constructor
  · rintro ⟨p,h⟩
    obtain ⟨z,hz,l,r⟩ := in_paint.mp p
    have e : 2*(z+t)=x := by
      by_contra hn
      exact h (in_paint.mpr ⟨z,hz,by omega,by omega⟩)
    refine ⟨z,in_ends.mpr ⟨hz,?_⟩,e⟩
    intro y hy a
    by_contra hn
    exact h (in_paint.mpr ⟨y,hy,by omega,by omega⟩)
  · rintro ⟨z,hz,rfl⟩
    obtain ⟨p,h⟩ := in_ends.mp hz
    refine ⟨in_paint.mpr ⟨z,p,by omega,le_rfl⟩,?_⟩
    intro b
    obtain ⟨y,hy,l,r⟩ := in_paint.mp b
    have := h y hy (by omega)
    omega

theorem components_eq (S : Finset ℕ) (t : ℕ) :
    components S t = (ends S t).card := by
  rw [components,boundary_eq,card_image_of_injective]
  intro a b h
  dsimp at h
  omega

theorem ends_anti (S : Finset ℕ) (h : t ≤ u) : ends S u ⊆ ends S t := by
  intro x hx
  obtain ⟨a,b⟩ := in_ends.mp hx
  exact in_ends.mpr ⟨a,fun y hy r => Nat.lt_of_le_of_lt (Nat.add_le_add_left h _) (b y hy r)⟩

theorem count (S : Finset ℕ) (s L i : ℕ) : profile S s L i = (losses S s L i).card := by
  rw [profile,components_eq,components_eq,losses,card_sdiff_of_subset]
  exact ends_anti S (by rw [Nat.succ_mul];omega)

theorem lost (h : x ∈ losses S s L i) :
    x ∈ S ∧ (∀ y ∈ S, x < y → x+(s+i*L) < y) ∧
       ∃ y ∈ S, x+(s+i*L) < y ∧ y ≤ x+(s+(i+1)*L) := by
  obtain ⟨p,q⟩ := mem_sdiff.mp h
  obtain ⟨a,b⟩ := in_ends.mp p
  refine ⟨a,b,?_⟩
  rw [in_ends] at q
  have := mt (And.intro a) q
  push Not at this
  obtain ⟨y,hy,c,d⟩ := this
  exact ⟨y,hy,b y hy c,d⟩

theorem different (h : i < j) : Disjoint (losses S s L i) (losses S s L j) := by
  refine disjoint_left.mpr fun x a b => (mem_sdiff.mp a).2 ?_
  exact ends_anti S (Nat.add_le_add_left (Nat.mul_le_mul_right L h) s) (mem_sdiff.mp b).1

theorem pair (h : k < profile S s L i) :
    ∃ x ∈ S, ∃ y ∈ S, k ≤ x ∧ x+(s+i*L) < y ∧ y ≤ x+(s+(i+1)*L) := by
  rw [count] at h
  obtain ⟨x,hx,w⟩ : ∃ x ∈ losses S s L i, k ≤ x := by
    by_contra! no
    have sub : losses S s L i ⊆ range k := fun z hz => mem_range.mpr (no z hz)
    have := card_le_card sub
    rw [card_range] at this
    omega
  obtain ⟨a,_,y,hy,l,r⟩ := lost hx
  exact ⟨x,a,y,hy,w,l,r⟩

end
end Erdos332.Flux

/-! ## Test -/

/-! No chosen subsequence and no clock or carrier as a parameter.
The window width certified by the two integer parameters is m*L. -/
namespace Erdos332.Flux
open Finset
open scoped Classical
set_option autoImplicit false
noncomputable section

def marks (A : Set ℕ) (N : ℕ) : Finset ℕ := (Iic N).filter (· ∈ A)
def Stage (S : Finset ℕ) (L m s k H b : ℕ) : Prop :=
  k+m ≤ H ∧
  (∀ i < H, profile S s L i ≤ (L+2*m)*b) ∧
  Dispersed (clip (profile S s L) b) H m k

def Test (A : Set ℕ) (L m : ℕ) : Prop :=
  0 < L ∧ 0 < m ∧ ∀ s < L, ∀ k, ∃ N H b, Stage (marks A N) L m s k H b

def Pass (A : Set ℕ) : Prop := ∃ L m, Test A L m

variable {L m s k H b j N : ℕ} {S : Finset ℕ} {A : Set ℕ}

theorem mem_marks {x : ℕ} : x ∈ marks A N ↔ x ≤ N ∧ x ∈ A := by simp [marks]

theorem Stage.many (t : Stage S L m s k H b) {U : Finset ℕ}
    (sub : U ⊆ range H) (n : U.card=m) :
    ∃ i ∈ U, k < profile S s L i := by
  obtain ⟨i,p,q⟩ := t.2.2.large sub n
  exact ⟨i,p,lt_of_lt_of_le q (min_le_right _ _)⟩

theorem Stage.block (t : Stage S L m s k H b) (h : j ≤ k) :
    ∃ x ∈ S, ∃ y ∈ S, k ≤ x ∧ x+(s+j*L) < y ∧ y ≤ x+(s+j*L)+m*L := by
  have sub : Ico j (j+m) ⊆ range H := by
    intro i hi
    have := (mem_Ico.mp hi).2
    exact mem_range.mpr (by have := t.1; omega)
  obtain ⟨i,hi,u⟩ := t.many sub (by simp)
  obtain ⟨x,hx,y,hy,xk,r,w⟩ := pair u
  obtain ⟨l,v⟩ := mem_Ico.mp hi
  have p := Nat.mul_le_mul_right L l
  have d := Nat.mul_le_mul_right L (show i+1 ≤ j+m from v)
  rw [Nat.add_mul j m L] at d
  exact ⟨x,hx,y,hy,xk,by omega,by omega⟩

theorem Test.positive (t : Test A L m) (N a : ℕ) :
    ∃ x ∈ A, ∃ y ∈ A, N ≤ x ∧ x+a < y ∧ y ≤ x+a+m*L := by
  obtain ⟨M,R,r,v⟩ := t.2.2 (a%L) (Nat.mod_lt _ t.1) (N+a/L)
  obtain ⟨x,hx,y,hy,xn,l,u⟩ := v.block (j:=a/L) (by omega)
  rw [Nat.mod_add_div'] at l u
  exact ⟨x,(mem_marks.mp hx).2,y,(mem_marks.mp hy).2,(Nat.le_add_right _ _).trans xn,l,u⟩

theorem Test.windows (t : Test A L m) (N : ℕ) (z : ℤ) :
    window A (m*L) N z := by
  have p : 0 < m*L := Nat.mul_pos t.2.1 t.1
  by_cases u : 0 < z
  · obtain ⟨x,hx,y,hy,xn,l,r⟩ := t.positive N (z-1).toNat
    exact ⟨y,x,hy,hx,by omega,xn,by omega,by omega⟩
  by_cases v : z + ((m*L:ℕ):ℤ) ≤ 0
  · obtain ⟨x,hx,y,hy,xn,l,r⟩ := t.positive N (-(z+((m*L:ℕ):ℤ))).toNat
    exact ⟨x,y,hx,hy,xn,by omega,by omega,by omega⟩
  obtain ⟨x,hx,_,_,xn,_⟩ := t.positive N 0
  exact ⟨x,x,hx,hx,xn,xn,by omega,by omega⟩

theorem Test.width (t : Test A L m) :
    ∀ z : ℤ, ∃ d ∈ D_A A, z ≤ d ∧ d < z+((m*L:ℕ):ℤ) := by
  intro z
  by_contra denial
  have small : ∀ d ∈ Set.Ico z (z+((m*L:ℕ):ℤ)), (witnesses A d).Finite := by
    intro d hd
    by_contra hi
    exact denial ⟨d,hi,hd.1,hd.2⟩
  obtain ⟨B,hB⟩ := (((Set.finite_Ico z _).biUnion small).image Prod.fst).bddAbove
  obtain ⟨x,y,hx,hy,xn,_,lo,hi⟩ := t.windows (B+1) z
  have : x ≤ B := hB ⟨(x,y),Set.mem_biUnion ⟨lo,hi⟩ ⟨hx,hy,rfl⟩,rfl⟩
  omega

theorem Pass.sufficient (p : Pass A) : HasBoundedGaps (D_A A) := by
  obtain ⟨L,m,t⟩ := p
  exact ⟨m*L,Nat.mul_pos t.2.1 t.1,t.width⟩

end
end Erdos332.Flux

/-! ## Change -/

/-! Edits of arbitrary finite sets. A lost merger can be charged to a
changed bit in its closed interval. A bit can serve twice only at a
shared endpoint, a possibility controlled by the three-point test. -/
namespace Erdos332.Flux
open Finset
set_option autoImplicit false

def edits (S T : Finset ℕ) := (S \ T) ∪ (T \ S)
def affected (S T : Finset ℕ) (s L H : ℕ) :=
  (range H).biUnion fun i => losses S s L i \ losses T s L i

def Left (S : Finset ℕ) (D x : ℕ) : Prop :=
  x ∈ S ∧ ∃ y ∈ S, x < y ∧ y ≤ x+D

def Charge (S T : Finset ℕ) (D x z : ℕ) : Prop :=
  z ∈ edits S T ∧ x ≤ z ∧ z ≤ x+D ∧ ∀ u ∈ S, x < u → z ≤ u

def Sparse (S : Finset ℕ) (B D : ℕ) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, B ≤ x → x < y → y < z → z ≤ x+D → False

variable {S T : Finset ℕ} {D x y z i s L H B : ℕ}

theorem changed (h : x ∈ losses S s L i) (g : x ∉ losses T s L i)
    (d : s+(i+1)*L ≤ D) : Left S D x ∧ ∃ z, Charge S T D x z := by
  obtain ⟨px,prev,a,ha,l,r⟩ := lost h
  refine ⟨⟨px,a,ha,by omega,by omega⟩,?_⟩
  by_cases tx : x ∈ T
  · by_cases te : x ∈ ends T (s+i*L)
    · have late : x ∈ ends T (s+(i+1)*L) := by
        by_contra no
        exact g (mem_sdiff.mpr ⟨te,no⟩)
      let U := S.filter fun v => x < v
      have ua : a ∈ U := mem_filter.mpr ⟨ha,by omega⟩
      have non : U.Nonempty := ⟨a,ua⟩
      let z := U.min' non
      have p := mem_filter.mp (show z ∈ U from min'_mem U non)
      have lo : z ≤ a := min'_le U a ua
      have nt : z ∉ T := fun zz => by
        have := (in_ends.mp late).2 z zz p.2
        omega
      refine ⟨z,mem_union_left _ (mem_sdiff.mpr ⟨p.1,nt⟩),p.2.le,by omega,?_⟩
      intro u hu xu
      exact min'_le U u (mem_filter.mpr ⟨hu,xu⟩)
    · rw [in_ends] at te
      have e := mt (And.intro tx) te
      push Not at e
      obtain ⟨z,tz,lz,rz⟩ := e
      have no : z ∉ S := fun p => (not_lt_of_ge rz) (prev z p lz)
      have le : s+i*L ≤ D := by rw [Nat.succ_mul] at d; omega
      refine ⟨z,mem_union_right _ (mem_sdiff.mpr ⟨tz,no⟩),lz.le,by omega,?_⟩
      intro u hu xu
      exact rz.trans (prev u hu xu).le
  · exact ⟨x,mem_union_left _ (mem_sdiff.mpr ⟨px,tx⟩),le_rfl,Nat.le_add_right _ _,
       fun _ _ e => e.le⟩

theorem charges (h : x ∈ affected S T s L H) :
    Left S (s+H*L) x ∧ ∃ z, Charge S T (s+H*L) x z := by
  obtain ⟨j,hj,b⟩ := mem_biUnion.mp h
  exact changed (mem_sdiff.mp b).1 (mem_sdiff.mp b).2
    (Nat.add_le_add_left (Nat.mul_le_mul_right L (mem_range.mp hj)) s)

theorem lost_sum (S T : Finset ℕ) (s L H : ℕ) :
    (∑ i ∈ range H, (profile S s L i - profile T s L i)) ≤
      (affected S T s L H).card := by
  unfold affected
  rw [card_biUnion]
  · apply sum_le_sum
    intro i _
    rw [count,count]
    have := card_sdiff_add_card_inter (losses S s L i) (losses T s L i)
    have b := card_le_card (inter_subset_right (s₁:=losses S s L i) (s₂:=losses T s L i))
    omega
  · intro i _ j _ ne
    have r : Disjoint (losses S s L i) (losses S s L j) :=
      ne.lt_or_gt.elim different (fun e => (different e).symm)
    exact r.mono sdiff_subset sdiff_subset

theorem any_change (S T : Finset ℕ) (s L H : ℕ) :
    (affected S T s L H).card ≤ 2*(edits S T).card := by
  classical
  let U := affected S T s L H
  have pick : ∀ x ∈ U, ∃ z, Charge S T (s+H*L) x z := fun _ h => (charges h).2
  choose! f hf using pick
  let g (x : ℕ) : ℕ × ℕ := (f x,if x=f x then 1 else 0)
  have b : U.card ≤ ((edits S T) ×ˢ range 2).card := by
    apply card_le_card_of_injOn g
    · intro a ha
      apply mem_product.mpr
      refine ⟨(hf a ha).1,mem_range.mpr ?_⟩
      dsimp [g]; split <;> decide
    · have ord : ∀ x ∈ U, ∀ y ∈ U, x < y → g x ≠ g y := by
        intro a ha b hb ab eq
        have c := (hf a ha).2.2.2 b (charges hb).1.1 ab
        have d := (hf b hb).2.1
        have e : f a=f b := congrArg Prod.fst eq
        have lo : a ≠ f a := by omega
        have hi : b = f b := by omega
        have hh : (if a=f a then (1:ℕ) else 0) = (if b=f b then (1:ℕ) else 0) :=
          congrArg Prod.snd eq
        rw [ite_eq_right lo,ite_eq_left hi] at hh
        omega
      intro a ha b hb e
      exact le_antisymm (le_of_not_gt fun l => ord b hb a ha l e.symm)
        (le_of_not_gt fun l => ord a ha b hb l e)
  simpa [card_product,Nat.mul_comm] using b

theorem sparse_change (p : Sparse S B (2*(s+H*L))) (T : Finset ℕ) :
    (affected S T s L H).card ≤ B+(edits S T).card := by
  classical
  let U := affected S T s L H
  have pick : ∀ x ∈ U, ∃ z, Charge S T (s+H*L) x z := fun _ h => (charges h).2
  choose! f hf using pick
  have b : (U \ range B).card ≤ (edits S T).card := by
    apply card_le_card_of_injOn f
    · exact fun a ha => (hf a (mem_sdiff.mp ha).1).1
    · have ord : ∀ x ∈ U \ range B, ∀ y ∈ U \ range B, x < y → f x ≠ f y := by
        intro a ha b hb ab eq
        obtain ⟨aa,ax⟩ := mem_sdiff.mp ha
        have bb := (mem_sdiff.mp hb).1
        obtain ⟨sb,c,sc,bc,cw⟩ := (charges bb).1
        have u := (hf a aa).2.2.1
        have v := (hf b bb).2.1
        exact p a (charges aa).1.1 b sb c sc (not_lt.mp (mt mem_range.mpr ax))
          ab bc (by omega)
      intro a ha b hb e
      exact le_antisymm (le_of_not_gt fun l => ord b hb a ha l e.symm)
        (le_of_not_gt fun l => ord a ha b hb l e)
  have c := card_sdiff_add_card_inter U (range B)
  have d : (U ∩ range B).card ≤ B := (card_le_card inter_subset_right).trans (by simp)
  change U.card ≤ _
  omega

end Erdos332.Flux

/-! ## Budget -/

/-! A finite transfer. The number of edits in the whole prefix is paid
once, even if an adversary chooses the edited positions after sampling. -/
namespace Erdos332.Flux
open Finset
set_option autoImplicit false

variable {S T : Finset ℕ} {L m s k b H B : ℕ}

theorem growth (S T : Finset ℕ) {i : ℕ} (h : i < H) :
    profile T s L i ≤ profile S s L i + 2*(edits S T).card := by
  have a : profile T s L i - profile S s L i ≤
      ∑ j ∈ range H, (profile T s L j - profile S s L j) :=
    single_le_sum (f:=fun j => profile T s L j - profile S s L j)
      (fun _ _ => Nat.zero_le _) (mem_range.mpr h)
  have w := (a.trans (lost_sum T S s L H)).trans (any_change T S s L H)
  rw [show edits T S = edits S T by exact union_comm _ _] at w
  omega

theorem transfer (size : k+m ≤ H) (sp : Sparse S B (2*(s+H*L)))
    (low : ∀ i < H, b ≤ profile S s L i)
    (high : ∀ i < H, profile S s L i + 2*(edits S T).card ≤ (L+2*m)*b)
    (room : B+(edits S T).card+2*k*m < m*b) :
    Stage T L m s k H b := by
  refine ⟨size,fun i hi => (growth S T hi).trans (high i hi),of_shortfall (by omega) ?_⟩
  have a : (∑ i ∈ range H, (b-profile T s L i)) ≤
      ∑ i ∈ range H, (profile S s L i-profile T s L i) :=
    sum_le_sum fun i hi => Nat.sub_le_sub_right (low i (mem_range.mp hi)) _
  have w := (a.trans (lost_sum S T s L H)).trans (sparse_change sp T)
  exact lt_of_le_of_lt (Nat.add_le_add_right w _) room

theorem robustness {A : Set ℕ} (l : 0 < L) (r : 0 < m)
    (h : ∀ s < L, ∀ k, ∃ N b B, ∃ S : Finset ℕ,
      Sparse S B (2*(s+(k+m)*L)) ∧
      (∀ i < k+m, b ≤ profile S s L i) ∧
      (∀ i < k+m, profile S s L i + 2*(edits S (marks A N)).card ≤ (L+2*m)*b) ∧
      B+(edits S (marks A N)).card+2*k*m < m*b) :
    Test A L m := by
  refine ⟨l,r,?_⟩
  intro s u k
  obtain ⟨N,b,B,S,p,x,y,z⟩ := h s u k
  exact ⟨N,k+m,b,transfer le_rfl p x y z⟩

end Erdos332.Flux

/-! ## Base -/

/-! Elementary analytic tools for the one-dimensional sampling argument. -/
namespace Erdos332.Flux.Law
open MeasureTheory Set intervalIntegral Filter Topology
set_option autoImplicit false
noncomputable section

def Good (f : ℝ → ℝ) : Prop := Measurable f ∧ ∃ c : ℝ, ∀ x, |f x| ≤ c

variable {f g : ℝ → ℝ} {a b d : ℝ}

theorem Good.on (h : Good f) (a b : ℝ) : IntervalIntegrable f volume a b := by
  obtain ⟨m,c,hc⟩ := h
  apply IntegrableOn.intervalIntegrable
  have : IsFiniteMeasure ((volume : Measure ℝ).restrict (uIcc a b)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact isCompact_uIcc.measure_lt_top⟩
  exact Integrable.of_bound m.aestronglyMeasurable c
    (Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact hc x)

theorem Good.const (x : ℝ) : Good fun _ => x :=
  ⟨measurable_const, |x|, fun _ => le_rfl⟩

theorem Good.add (h : Good f) (u : Good g) : Good fun x => f x + g x := by
  obtain ⟨m,c,e⟩ := h
  obtain ⟨n,d,p⟩ := u
  exact ⟨m.add n,c+d,fun x => (abs_add_le _ _).trans (add_le_add (e x) (p x))⟩

theorem Good.sub (h : Good f) (u : Good g) : Good fun x => f x - g x := by
  obtain ⟨m,c,e⟩ := h
  obtain ⟨n,d,p⟩ := u
  exact ⟨m.sub n,c+d,fun x => (abs_sub _ _).trans (add_le_add (e x) (p x))⟩

theorem Good.mul (h : Good f) (u : Good g) : Good fun x => f x * g x := by
  obtain ⟨m,c,e⟩ := h
  obtain ⟨n,d,p⟩ := u
  exact ⟨m.mul n,c*d,fun x => by
    rw [abs_mul]
    exact mul_le_mul (e x) (p x) (abs_nonneg _) ((abs_nonneg _).trans (e x))⟩

theorem Good.square (h : Good f) : Good fun x => (f x)^2 := by
  simpa only [pow_two] using h.mul h

theorem Good.additive {ι : Type} (s : Finset ι) (G : ι → ℝ → ℝ) (h : ∀ i, Good (G i)) :
    Good fun x => ∑ i ∈ s, G i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Good.const 0
  | insert p u e ih => simpa only [Finset.sum_insert e] using (h p).add ih

def avg (f : ℝ → ℝ) := ∫ x in (0:ℝ)..1, f x
def dev (f : ℝ → ℝ) (x : ℝ) := f x - avg f

theorem Good.dev (h : Good f) : Good (Law.dev f) := h.sub (Good.const _)

theorem centered (h : Good f) : avg (dev f) = 0 := by
  unfold avg dev
  rw [integral_sub (h.on _ _) intervalIntegrable_const,intervalIntegral.integral_const]
  simp [avg]

theorem low_period (h : Good f) (box : ∀ x, |f x| ≤ 1) (p : 0 < d)
    (period : Function.Periodic f d)
    (z : ∫ x in (0:ℝ)..d, f x = 0) (a b : ℝ) :
    |∫ x in a..b, f x| ≤ d := by
  let k := ⌊(b-a)/d⌋
  have E := period.intervalIntegral_add_zsmul_eq k a h.on
  have l := period.intervalIntegral_add_eq a 0
  rw [zero_add,z] at l
  rw [l,smul_zero,zsmul_eq_mul] at E
  have r := integral_add_adjacent_intervals (h.on a (a+k*d)) (h.on _ b)
  rw [E,zero_add] at r
  have lo : (k:ℝ)*d ≤ b-a := (le_div_iff₀ p).mp (Int.floor_le _)
  have hi : b-a < ((k:ℝ)+1)*d := (div_lt_iff₀ p).mp (Int.lt_floor_add_one _)
  have I := norm_integral_le_of_norm_le_const (a:=a+(k:ℝ)*d) (b:=b) (f:=f) (C:=1)
    (fun x _ => by rw [Real.norm_eq_abs];exact box x)
  rw [r,Real.norm_eq_abs,one_mul] at I
  exact I.trans (abs_le.mpr ⟨by linarith, by linarith⟩)

end
end Erdos332.Flux.Law

/-! ## Pulse -/

/-! Exact mean and discrepancy on an arbitrary interval for one shrinking target.
Endpoint hits on the target boundary are excluded. -/
namespace Erdos332.Flux.Law
open MeasureTheory Set intervalIntegral Filter Topology
open scoped Classical
set_option autoImplicit false
noncomputable section

def Unit (f : ℝ → ℝ) : Prop := Good f ∧ ∀ x, 0 ≤ f x ∧ f x ≤ 1

variable {f g : ℝ → ℝ} {a b d r : ℝ} {n : ℕ}

theorem Unit.mul (h : Unit f) (k : Unit g) : Unit fun x => f x * g x := by
  refine ⟨h.1.mul k.1,fun x => ⟨mul_nonneg (h.2 x).1 (k.2 x).1,?_⟩⟩
  calc
    _ ≤ 1 * 1 := mul_le_mul (h.2 x).2 (k.2 x).2 (k.2 x).1 zero_le_one
    _ = _ := one_mul _

theorem Unit.mean (h : Unit f) : 0 ≤ avg f ∧ avg f ≤ 1 := by
  constructor
  · exact intervalIntegral.integral_nonneg zero_le_one fun x _ => (h.2 x).1
  · have s := integral_mono_on (a:=(0:ℝ)) (b:=1) zero_le_one (h.1.on _ _)
      ((Good.const 1).on _ _) (fun x _ => (h.2 x).2)
    simpa [avg] using s

theorem Unit.bounded (h : Unit f) (x : ℝ) : |dev f x| ≤ 1 := by
  obtain ⟨l,u⟩ := h.mean
  obtain ⟨p,q⟩ := h.2 x
  unfold dev
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem Unit.cancel (h : Unit f) (pos : 0 < n) (p : Function.Periodic f (n:ℝ)⁻¹)
    (a b : ℝ) : |∫ x in a..b, dev f x| ≤ (n:ℝ)⁻¹ := by
  have hn : (0:ℝ) < n := by exact_mod_cast pos
  have q : Function.Periodic (dev f) (n:ℝ)⁻¹ := fun x => by simp [dev,p x]
  apply low_period h.1.dev h.bounded (inv_pos.mpr hn) q _ a b
  have s := q.intervalIntegral_add_zsmul_eq (n:ℤ) 0 h.1.dev.on
  rw [zero_add,zero_add,zsmul_eq_mul,zsmul_eq_mul,Int.cast_natCast,
    mul_inv_cancel₀ hn.ne',show (∫ x in (0:ℝ)..1, dev f x) = 0 from centered h.1] at s
  exact (mul_eq_zero.mp s.symm).resolve_left hn.ne'

def pulse (r x : ℝ) : ℝ := if Returns.Near x 0 r then 1 else 0
def gate (n : ℕ) (r x : ℝ) := pulse r (n*x)

theorem pulse_measurable (r : ℝ) : Measurable (pulse r) := by
  have e : {x : ℝ | Returns.Near x 0 r} = ⋃ k : ℤ, {x : ℝ | |x-k| < r} := by
    ext x; simp [Returns.Near]
  exact Measurable.ite (show MeasurableSet {x : ℝ | Returns.Near x 0 r} by
    rw [e]; exact MeasurableSet.iUnion fun k => (isOpen_lt
      (continuous_id.sub continuous_const).abs continuous_const).measurableSet) measurable_const measurable_const

theorem pulse_range (r x : ℝ) : pulse r x = 0 ∨ pulse r x = 1 := by
  unfold pulse;split <;> simp

theorem pulse_unit (r : ℝ) : Unit (pulse r) := by
  refine ⟨⟨pulse_measurable r,1,fun x => ?_⟩,fun x => ?_⟩ <;>
    rcases pulse_range r x with h|h <;> simp [h]

theorem gate_unit (n : ℕ) (r : ℝ) : Unit (gate n r) :=
  ⟨⟨(pulse_measurable r).comp (measurable_const.mul measurable_id),1,
     fun x => by rcases pulse_range r (n*x) with h|h <;> simp [gate,h]⟩,
   fun x => (pulse_unit r).2 _⟩

theorem pulse_period (r : ℝ) : Function.Periodic (pulse r) 1 := by
  intro x
  have e : Returns.Near (x+1) 0 r ↔ Returns.Near x 0 r := by
    constructor
    · rintro ⟨k,h⟩
      refine ⟨k-1,?_⟩
      rw [show x-((k-1:ℤ):ℝ)-0=x+1-k-0 by push_cast;ring]
      exact h
    · rintro ⟨k,h⟩
      refine ⟨k+1,?_⟩
      rw [show x+1-((k+1:ℤ):ℝ)-0=x-k-0 by push_cast;ring]
      exact h
  simp only [pulse,e]

theorem gate_period (pos : 0 < n) (r : ℝ) :
    Function.Periodic (gate n r) (n:ℝ)⁻¹ := by
  intro x
  have hn : (n:ℝ) ≠ 0 := by positivity
  rw [gate,mul_add,mul_inv_cancel₀ hn,pulse_period r _]
  rfl

theorem gate_cut (pos : 0 < n) (r a b : ℝ) :
    |∫ x in a..b, dev (gate n r) x| ≤ (n:ℝ)⁻¹ :=
  (gate_unit n r).cancel pos (gate_period pos r) a b

end
end Erdos332.Flux.Law

/-! ## Mean -/

/-! The exact mean is used at the slowest divergence rates. -/
namespace Erdos332.Flux.Law
open MeasureTheory Set intervalIntegral Filter Topology
open scoped Classical
set_option autoImplicit false
noncomputable section
variable {n : ℕ} {r : ℝ}

theorem pulse_interval (hr : r ≤ 1/2) {x : ℝ} (a : -(1/2) ≤ x) (b : x ≤ 1/2) :
    pulse r x = (Ioo (-r) r).indicator (fun _ => (1:ℝ)) x := by
  have e : Returns.Near x 0 r ↔ x ∈ Ioo (-r) r := by
    constructor
    · rintro ⟨k,w⟩
      rw [abs_lt] at w
      have u : k < 1 := by exact_mod_cast (show (k:ℝ) < 1 by linarith)
      have v : -1 < k := by exact_mod_cast (show (-1:ℝ) < k by linarith)
      rw [show k=0 by omega,Int.cast_zero,sub_zero,sub_zero] at w
      exact w
    · rintro ⟨l,u⟩
      exact ⟨0,by rw [Int.cast_zero,sub_zero,sub_zero,abs_lt]; exact ⟨l,u⟩⟩
  simp only [pulse,e,Set.indicator]

theorem pulse_mean (pr : 0 ≤ r) (hr : r ≤ 1/2) : avg (pulse r) = 2*r := by
  have e := (pulse_period r).intervalIntegral_add_eq 0 (-(1/2))
  rw [zero_add,show -(1/2:ℝ)+1=1/2 by norm_num] at e
  have m : (-(1/2):ℝ) ≤ 1/2 := by norm_num
  have a : EqOn (pulse r) ((Ioo (-r) r).indicator (fun _ => (1:ℝ))) (uIcc (-(1/2)) (1/2)) := by
    rw [uIcc_of_le m]
    exact fun _ h => pulse_interval hr h.1 h.2
  have s : Ioo (-r) r ⊆ Ioc (-(1/2)) (1/2) :=
    fun x h => ⟨lt_of_le_of_lt (by linarith) h.1,h.2.le.trans hr⟩
  rw [avg,e,intervalIntegral.integral_congr a,integral_of_le m,
    setIntegral_indicator measurableSet_Ioo,inter_eq_self_of_subset_right s,
    setIntegral_const,Real.volume_real_Ioo,max_eq_left (by linarith),smul_eq_mul]
  ring

theorem gate_mean (p : 0 < n) (pr : 0 ≤ r) (hr : r ≤ 1/2) : avg (gate n r) = 2*r := by
  have t := (pulse_period r).intervalIntegral_add_zsmul_eq (n:ℤ) 0 (pulse_unit r).1.on
  rw [zero_add,zero_add,zsmul_eq_mul,zsmul_eq_mul,Int.cast_natCast,mul_one] at t
  change (∫ x in (0:ℝ)..1,pulse r (n*x))=_
  rw [integral_comp_mul_left _ (by positivity),mul_zero,mul_one,t,smul_eq_mul,
    inv_mul_cancel_left₀ (by positivity)]
  exact pulse_mean pr hr

end
end Erdos332.Flux.Law

/-! ## Slices -/

/-! A multiplier costs the number of interval pieces, even for
strictly open gates and when the pieces are cut at zero or one. -/
namespace Erdos332.Flux.Law
open MeasureTheory Set intervalIntegral Filter Topology
open scoped Classical
set_option autoImplicit false
noncomputable section

def Flat (f : ℝ → ℝ) (e : ℝ) : Prop :=
  ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ 1 → |∫ x in a..b, f x| ≤ e

def part (n i : ℕ) (r : ℝ) := Ioo (((i:ℝ)-r)/n) (((i:ℝ)+r)/n)

variable {n : ℕ} {a b e r x : ℝ} {f : ℝ → ℝ}

theorem slice_bound (p : Flat f e) (l : 0 ≤ a) (v : a ≤ b) (u : b ≤ 1) (c d : ℝ) :
    |∫ t in a..b, (Ioo c d).indicator f t| ≤ e := by
  rw [integral_of_le v,setIntegral_indicator measurableSet_Ioo]
  have z : Ioc a b ∩ Ioo c d =ᵐ[volume] Ioc a b ∩ Ioc c d := by
    filter_upwards [Ioo_ae_eq_Ioc (μ:=volume) (a:=c) (b:=d)] with x k
    simp only [mem_inter_iff,k]
  rw [setIntegral_congr_set z,Ioc_inter_Ioc]
  by_cases h : max a c ≤ min b d
  · rw [← integral_of_le h]
    exact p _ _ (l.trans (le_max_left _ _)) h ((min_le_left _ _).trans u)
  rw [Ioc_eq_empty_of_le (le_of_not_ge h),setIntegral_empty,abs_zero]
  have g := p 0 0 le_rfl le_rfl zero_le_one
  simpa using g

theorem in_part (q : 0 < n) (i : ℕ) :
    x ∈ part n i r ↔ |(n:ℝ)*x-i| < r := by
  have t : 0 < (n:ℝ) := by exact_mod_cast q
  rw [part,mem_Ioo,div_lt_iff₀ t,lt_div_iff₀ t,abs_lt,mul_comm x]
  constructor <;> intro k <;> constructor <;> linarith

theorem split_gate (p : 0 < n) (h : r ≤ 1/2) (f : ℝ → ℝ) (l : 0 ≤ x) (u : x ≤ 1) :
    gate n r x * f x = ∑ i ∈ Finset.range (n+1), (part n i r).indicator f x := by
  have t : (0:ℝ) < n := by exact_mod_cast p
  have a : (0:ℝ) ≤ n*x := mul_nonneg t.le l
  have b : (n:ℝ)*x ≤ n := by simpa using mul_le_mul_of_nonneg_left u t.le
  unfold gate pulse
  split
  next v =>
    obtain ⟨k,y⟩ := v
    rw [sub_zero,abs_lt] at y
    have low : -1 < k := by exact_mod_cast (show (-1:ℝ) < k by linarith)
    have hi : k < (n:ℤ)+1 := by exact_mod_cast (show (k:ℝ) < n+1 by linarith)
    let i := k.toNat
    have ik : (i:ℝ)=k := by exact_mod_cast (show (i:ℤ)=k by dsimp [i];omega)
    have m : i ∈ Finset.range (n+1) := Finset.mem_range.mpr (by dsimp [i];omega)
    rw [one_mul,Finset.sum_eq_single_of_mem i m,indicator_of_mem
      ((in_part p i).mpr (by rw [ik,abs_lt]; exact y))]
    intro j _ ne
    apply indicator_of_notMem
    intro w
    have g := abs_lt.mp ((in_part p j).mp w)
    rcases ne.lt_or_gt with q|q
    · have d : (j:ℝ)+1 ≤ i := by exact_mod_cast q
      linarith
    have d : (i:ℝ)+1 ≤ j := by exact_mod_cast q
    linarith
  next v =>
    rw [zero_mul]
    symm
    apply Finset.sum_eq_zero
    intro i _
    apply indicator_of_notMem
    intro w
    apply v
    refine ⟨i,?_⟩
    rw [sub_zero,Int.cast_natCast]
    exact (in_part p i).mp w

theorem Flat.gate_mul (g : Flat f e) (u : Good f) (p : 0 < n) (h : r ≤ 1/2) :
    Flat (fun x => gate n r x * f x) (((n:ℝ)+1)*e) := by
  intro a b l m v
  have E : EqOn (fun x => gate n r x * f x)
      (fun x => ∑ i ∈ Finset.range (n+1), (part n i r).indicator f x) (uIcc a b) := by
    rw [uIcc_of_le m];exact fun _ x => split_gate p h _ (l.trans x.1) (x.2.trans v)
  have gI : ∀ i ∈ Finset.range (n+1),
      IntervalIntegrable ((part n i r).indicator f) volume a b := by
    intro i _
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le m]
    exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le m).mp
      (u.on a b)).indicator measurableSet_Ioo
  rw [intervalIntegral.integral_congr E,intervalIntegral.integral_finsetSum gI]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have h' := Finset.sum_le_card_nsmul (Finset.range (n+1))
    (fun i => |∫ t in a..b, (part n i r).indicator f t|) e
      (fun _ _ => slice_bound g l m v _ _)
  simpa [nsmul_eq_mul] using h'

end
end Erdos332.Flux.Law

/-! ## Signal -/

/-! Two families of signals. The frequency may depend on the time
and on arbitrary fixed side information. -/
namespace Erdos332.Flux.Law
open MeasureTheory Set intervalIntegral Filter Topology
open scoped Classical
set_option autoImplicit false
noncomputable section

structure Signal (f : ℝ → ℝ) (q : ℕ) : Prop where
  unit : Unit f
  flat : Flat (dev f) (2/(q:ℝ))
  cost : ∀ {g e}, Good g → Flat g e → |avg (fun x => f x * g x)| ≤ 4*q^3*e

def doubleGate (q : ℕ) (r x : ℝ) := gate q r x * gate (q^2) r x

variable {f g : ℝ → ℝ} {a b d r e c : ℝ} {n q : ℕ}

theorem Flat.pos (h : Flat f e) : 0 ≤ e :=
  (abs_nonneg _).trans (h 0 1 le_rfl zero_le_one le_rfl)

theorem gate_signal (p : 0 < q) (u : q ≤ 2*n) (v : n ≤ 2*q)
    (h : r ≤ 1/2) : Signal (gate n r) q := by
  have t : 0 < n := by omega
  have y : (1:ℝ) ≤ q := by exact_mod_cast p
  have a : (q:ℝ) ≤ 2*n := by exact_mod_cast u
  have b : (n:ℝ) ≤ 2*q := by exact_mod_cast v
  refine ⟨gate_unit _ _,?_,?_⟩
  · intro l d _ _ _
    apply (gate_cut t r l d).trans
    rw [inv_eq_one_div,div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  · intro g e w z
    apply (z.gate_mul w t h 0 1 le_rfl zero_le_one le_rfl).trans
    apply mul_le_mul_of_nonneg_right _ z.pos
    have := pow_le_pow_right₀ y (show 1 ≤ 3 by decide)
    linarith

theorem double_period (p : 0 < q) (r : ℝ) :
    Function.Periodic (doubleGate q r) (q:ℝ)⁻¹ := by
  have t := (gate_period (n:=q^2) (by positivity) r).nsmul q
  rw [nsmul_eq_mul,Nat.cast_pow,show (q:ℝ)*((q:ℝ)^2)⁻¹=(q:ℝ)⁻¹ by
    have : (0:ℝ) < q := by exact_mod_cast p
    field_simp] at t
  exact (gate_period p r).mul t

theorem double_unit (q : ℕ) (r : ℝ) : Unit (doubleGate q r) :=
  (gate_unit _ _).mul (gate_unit _ _)

theorem double_signal (p : 0 < q) (h : r ≤ 1/2) : Signal (doubleGate q r) q := by
  refine ⟨double_unit _ _,?_,?_⟩
  · intro l d _ _ _
    apply ((double_unit _ _).cancel p (double_period p r) l d).trans
    rw [inv_eq_one_div]
    exact div_le_div_of_nonneg_right (by norm_num) (by positivity)
  · intro g e w z
    have y : (1:ℝ) ≤ q := by exact_mod_cast p
    have t := (z.gate_mul w (n:=q^2) (by positivity) h).gate_mul
      ((gate_unit _ _).1.mul w) p h 0 1 le_rfl zero_le_one le_rfl
    simp only [avg,doubleGate,mul_assoc]
    rw [Nat.cast_pow,← mul_assoc] at t
    apply t.trans
    rw [show (4:ℝ) * (q^3 * e)=4*q^3*e by ring]
    apply mul_le_mul_of_nonneg_right _ z.pos
    have a := pow_le_pow_right₀ y (show 1 ≤ 3 by decide)
    have b := pow_le_pow_right₀ y (show 2 ≤ 3 by decide)
    linarith

theorem double_mean (p : 0 < q) (u : 0 ≤ r) (h : r ≤ 1/2) :
    |avg (doubleGate q r)-4*r^2| ≤ 2/(q:ℝ) := by
  have y : (1:ℝ) ≤ q := by exact_mod_cast p
  have w : Flat (dev (gate (q^2) r)) ((↑(q^2:ℕ):ℝ)⁻¹) :=
    fun a b _ _ _ => gate_cut (by positivity) r a b
  have t := w.gate_mul (gate_unit _ _).1.dev p h 0 1 le_rfl zero_le_one le_rfl
  have id : (∫ x in (0:ℝ)..1,gate q r x * dev (gate (q^2) r) x) =
      avg (doubleGate q r) - 4*r^2 := by
    simp only [dev,mul_sub]
    rw [intervalIntegral.integral_sub (((gate_unit q r).1.mul (gate_unit (q^2) r).1).on _ _)
      (((gate_unit q r).1.mul (Good.const (avg (gate (q^2) r)))).on _ _),intervalIntegral.integral_mul_const,
      gate_mean (n:=q^2) (by positivity) u h]
    change avg (doubleGate q r) - avg (gate q r) * (2*r)=_
    rw [gate_mean p u h];ring
  rw [id,Nat.cast_pow] at t
  apply t.trans
  rw [← div_eq_mul_inv,div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith

theorem Signal.scale (s : Signal f q) (a : 0 ≤ c) (b : c ≤ 1) :
    Signal (fun x => c * f x) q := by
  have d : dev (fun x => c*f x) = fun x => c * dev f x := by
    ext x;rw [dev,avg,intervalIntegral.integral_const_mul,dev,avg,mul_sub]
  refine ⟨(show Unit (fun _ => c) from ⟨Good.const _,fun _ => ⟨a,b⟩⟩).mul s.unit,?_,?_⟩
  · rw [d]
    intro x y l k m
    rw [intervalIntegral.integral_const_mul,abs_mul,abs_of_nonneg a]
    exact (mul_le_of_le_one_left (abs_nonneg _) b).trans (s.flat x y l k m)
  · intro g e v w
    simp only [avg,mul_assoc c,intervalIntegral.integral_const_mul,abs_mul,abs_of_nonneg a]
    exact (mul_le_of_le_one_left (abs_nonneg _) b).trans (s.cost v w)

end
end Erdos332.Flux.Law

/-! ## Cov -/

/-! Integrated square discrepancy, with adjacent samples kept separate.
No assumption of independence is made. -/
namespace Erdos332.Flux.Law
open MeasureTheory Set intervalIntegral Filter Topology
open scoped Classical
set_option autoImplicit false
noncomputable section

def cov (f g : ℝ → ℝ) := avg fun x => dev f x * dev g x
def observed (F : ℕ → ℝ → ℝ) (N : ℕ) (x : ℝ) := ∑ i ∈ Finset.range N, F i x
def total (F : ℕ → ℝ → ℝ) (N : ℕ) := ∑ i ∈ Finset.range N, avg (F i)
def residual (F : ℕ → ℝ → ℝ) (N : ℕ) (x : ℝ) := observed F N x - total F N
def spread (F : ℕ → ℝ → ℝ) (N : ℕ) := avg fun x => (residual F N x)^2

variable {f g : ℝ → ℝ} {F : ℕ → ℝ → ℝ}
variable {q t : ℕ}

theorem Good.avg_add (a : Good f) (b : Good g) :
    avg (fun x => f x + g x)=avg f + avg g :=
  intervalIntegral.integral_add (a.on _ _) (b.on _ _)

theorem Good.avg_sub (a : Good f) (b : Good g) :
    avg (fun x => f x - g x)=avg f - avg g :=
  intervalIntegral.integral_sub (a.on _ _) (b.on _ _)

theorem cov_dev (a : Good f) (b : Good g) :
    cov f g = avg (fun x => f x * dev g x) := by
  unfold cov
  simp only [show ∀ x, dev f x = f x - avg f from fun _ => rfl,sub_mul]
  rw [(a.mul b.dev).avg_sub ((Good.const _).mul b.dev)]
  have z : avg (fun x => avg f * dev g x) = avg f * avg (dev g) :=
    intervalIntegral.integral_const_mul _ _
  rw [z,centered b,mul_zero,sub_zero]

theorem cov_le (a : Unit f) (b : Unit g) : cov f g ≤ avg g := by
  rw [cov_dev a.1 b.1]
  apply intervalIntegral.integral_mono_on zero_le_one
    ((a.1.mul b.1.dev).on _ _) (b.1.on _ _)
  intro x _
  change f x * (g x - avg g) ≤ g x
  exact (mul_le_mul_of_nonneg_left (sub_le_self _ b.mean.1) (a.2 x).1).trans
    (mul_le_of_le_one_left (b.2 x).1 (a.2 x).2)

theorem Signal.cov_le (a : Signal f q) (b : Signal g t) :
    cov f g ≤ 4*q^3*(2/(t:ℝ)) := by
  rw [cov_dev a.unit.1 b.unit.1]
  exact (le_abs_self _).trans (a.cost b.unit.1.dev b.flat)

theorem residual_sum (F : ℕ → ℝ → ℝ) (N : ℕ) (x : ℝ) :
    residual F N x = ∑ i ∈ Finset.range N, dev (F i) x := by
  simp [residual,observed,total,dev,Finset.sum_sub_distrib]

theorem residual_good (a : ∀ i, Good (F i)) (N : ℕ) : Good (residual F N) := by
  exact (Good.additive _ F a).sub (Good.const _)

theorem spread_next (a : ∀ i, Good (F i)) (n : ℕ) :
    spread F (n+1)=spread F n + 2*(∑ i ∈ Finset.range n, cov (F i) (F n)) +
      cov (F n) (F n) := by
  let r := residual F n
  let h := dev (F n)
  have gr : Good r := residual_good a n
  have gh : Good h := (a n).dev
  have recu : (fun x => (residual F (n+1) x)^2) =
      fun x => (r x)^2 + 2*(r x*h x) + h x*h x := by
    ext x; unfold r h; rw [residual_sum,Finset.sum_range_succ,residual_sum];ring
  have prod : (fun x => r x*h x) =
      fun x => ∑ i ∈ Finset.range n, dev (F i) x * h x := by
    ext x;unfold r;rw [residual_sum,Finset.sum_mul]
  unfold spread
  rw [recu,(gr.square.add ((Good.const _).mul (gr.mul gh))).avg_add (gh.mul gh),
    gr.square.avg_add ((Good.const _).mul (gr.mul gh))]
  have z : avg (fun x => 2 * (r x*h x)) = 2 * ∑ i ∈ Finset.range n, cov (F i) (F n) := by
    change avg ((fun k x => 2*k x) (fun x => r x*h x))=_
    rw [prod]
    unfold avg
    rw [intervalIntegral.integral_const_mul]
    congr 1
    exact intervalIntegral.integral_finsetSum (f:=fun i x => dev (F i) x*h x)
      (fun i _ => ((a i).dev.mul gh).on _ _)
  rw [z]; rfl

end
end Erdos332.Flux.Law

/-! ## Variance -/

/-! A uniform second moment for arbitrary masks. The two samples in
adjacent rows need not mix well at all. -/
namespace Erdos332.Flux.Law
open MeasureTheory Set intervalIntegral Filter Topology
open scoped Classical
set_option autoImplicit false
noncomputable section

structure Cubic (q : ℕ → ℕ) : Prop where
  start : 2 ≤ q 0
  next : ∀ i, (q i)^3 ≤ q (i+1)

variable {q : ℕ → ℕ} {F : ℕ → ℝ → ℝ}

theorem Cubic.min (c : Cubic q) (i : ℕ) : 2 ≤ q i := by
  induction i with
  | zero => exact c.start
  | succ i h => exact (h.trans (Nat.le_self_pow (by decide : 3 ≠ 0) _)).trans (c.next i)

theorem Cubic.twice (c : Cubic q) (i : ℕ) : 2 * q i ≤ q (i+1) := by
  have a := (c.min i).trans (Nat.le_self_pow (by decide : 2 ≠ 0) _)
  have := Nat.mul_le_mul_right (q i) a
  exact this.trans (by rw [← pow_succ];exact c.next i)

theorem Cubic.mono (c : Cubic q) : StrictMono q := by
  apply strictMono_nat_of_lt_succ
  intro i
  have := c.twice i
  have := c.min i
  omega

theorem Cubic.clock (c : Cubic q) : Returns.Clock q := by
  refine ⟨c.mono,fun d => ?_⟩
  filter_upwards [eventually_gt_atTop d] with i t
  have idq : i ≤ q i := c.mono.id_le i
  have := c.twice i
  omega

theorem Cubic.geo (c : Cubic q) (i : ℕ) : 2^i ≤ q i := by
  induction i with
  | zero => simpa using (show 1 ≤ q 0 from le_trans (by decide) c.start)
  | succ i h => rw [pow_succ'];exact (Nat.mul_le_mul_left 2 h).trans (c.twice i)

theorem Cubic.inverse (c : Cubic q) (i : ℕ) : (1:ℝ)/(q i:ℝ) ≤ (1/2:ℝ)^i := by
  rw [div_pow,one_pow]
  exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast c.geo i)

theorem Cubic.over (c : Cubic q) (i : ℕ) :
    (i:ℝ) * (4*(q i:ℝ)*(2/(q (i+1):ℝ))) ≤ 8*(1/2:ℝ)^i := by
  have a : (i:ℝ) ≤ q i := by exact_mod_cast c.mono.id_le i
  have b : (q i:ℝ)^3 ≤ q (i+1) := by exact_mod_cast c.next i
  have p : 0 < (q i:ℝ) := by exact_mod_cast (show 0 < q i by have := c.min i;omega)
  apply le_trans _ (mul_le_mul_of_nonneg_left (c.inverse i) (by norm_num : (0:ℝ) ≤ 8))
  calc
    _ ≤ (q i:ℝ) * (4*q i*(2/((q i:ℝ)^3))) := by gcongr
    _ = _ := by field_simp;ring

theorem Cubic.row (c : Cubic q) (g : ∀ i, Signal (F i) (q i)) (n : ℕ) :
    ∑ i ∈ Finset.range n, cov (F i) (F n) ≤ avg (F n)+16*(1/2:ℝ)^n := by
  cases n with
  | zero => simp only [Finset.range_zero,Finset.sum_empty,pow_zero,mul_one]
            linarith [(g 0).unit.mean.1]
  | succ j =>
    have u := Finset.sum_le_card_nsmul (Finset.range j)
        (fun i => cov (F i) (F (j+1))) (4*(q j:ℝ)*(2/(q (j+1):ℝ))) (by
      intro i e
      have l : q i ^ 3 ≤ q j := (c.next i).trans (c.mono.monotone (Finset.mem_range.mp e))
      have l' : (q i:ℝ)^3 ≤ q j := by exact_mod_cast l
      apply ((g i).cov_le (g (j+1))).trans
      gcongr)
    rw [Finset.card_range,nsmul_eq_mul] at u
    rw [Finset.sum_range_succ,pow_succ]
    linarith [u.trans (c.over j), cov_le (g j).unit (g (j+1)).unit]

theorem Cubic.spread_bound (c : Cubic q) (g : ∀ i, Signal (F i) (q i)) (n : ℕ) :
    spread F n ≤ 3*total F n + 64 := by
  suffices spread F n ≤ 3*total F n + 64*(1-(1/2:ℝ)^n) by
    linarith [show (0:ℝ) ≤ (1/2:ℝ)^n by positivity]
  induction n with
  | zero => simp [spread,residual,observed,total,avg]
  | succ i h =>
    have v : total F (i+1) = total F i + avg (F i) := Finset.sum_range_succ _ _
    rw [spread_next (fun i => (g i).unit.1),v,pow_succ]
    linarith [c.row g i,cov_le (g i).unit (g i).unit]

end
end Erdos332.Flux.Law

/-! ## Law -/

/-! Fluctuations are negligible along any given deterministic sequence of
cutoffs for which the reciprocal normalization is summable. -/
namespace Erdos332.Flux.Law
open MeasureTheory Set intervalIntegral Filter Topology
open scoped Classical
set_option autoImplicit false
noncomputable section

def law : Measure ℝ := volume.restrict (Ioc 0 1)

theorem ae_sum {f : ℕ → ℝ → ℝ} (g : ∀ i, Good (f i)) (p : ∀ i x, 0 ≤ f i x)
    (s : Summable fun i => avg (f i)) :
    ∀ᵐ x ∂law, Tendsto (fun n => f n x) atTop (𝓝 0) := by
  let U (i : ℕ) (x : ℝ) := ENNReal.ofReal (f i x)
  have m : ∀ i, Measurable (U i) := fun i => (g i).1.ennreal_ofReal
  have int : ∀ i, ∫⁻ x, U i x ∂law = ENNReal.ofReal (avg (f i)) := by
    intro i
    have e : Integrable (f i) law :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp ((g i).on 0 1)
    rw [avg,integral_of_le zero_le_one]
    exact (ofReal_integral_eq_lintegral_ofReal e (Eventually.of_forall (p i))).symm
  have fin : (∫⁻ x, ∑' i, U i x ∂law) ≠ ⊤ := by
    rw [lintegral_tsum (fun i => (m i).aemeasurable)]
    simp only [int]
    rw [← ENNReal.ofReal_tsum_of_nonneg (f:=fun i => avg (f i)) (fun i =>
       intervalIntegral.integral_nonneg zero_le_one (fun x _ => p i x)) s]
    exact ENNReal.ofReal_ne_top
  filter_upwards [ae_lt_top (Measurable.tsum m) fin] with x hx
  have t := (ENNReal.summable_toReal (ne_of_lt hx)).tendsto_atTop_zero
  simpa only [U,ENNReal.toReal_ofReal (p _ _)] using t

structure Fast (w : ℕ → ℝ) : Prop where
  large : Tendsto w atTop atTop
  cost : Summable fun n => 1/w n

variable {F : ℕ → ℝ → ℝ} {w : ℕ → ℝ} {q : ℕ → ℕ} {C : ℝ}

theorem Fast.ae (h : Fast w) (c : Cubic q) (g : ∀ i, Signal (F i) (q i)) (j : ℕ → ℕ)
    (b : ∀ᶠ n in atTop, total F (j n) ≤ C*w n) :
    ∀ᵐ x ∂law, Tendsto (fun n => residual F (j n) x / w n) atTop (𝓝 0) := by
  let φ (n : ℕ) (x : ℝ) := (residual F (j n) x / w n)^2
  have u : ∀ n, Good (φ n) := by
    intro n
    simp only [φ,div_eq_mul_inv]
    exact ((residual_good (F:=F) (fun i => (g i).unit.1) (j n)).mul (Good.const _)).square
  have s : Summable fun n => avg (φ n) := by
    apply Summable.of_norm_bounded_eventually (h.cost.mul_left (3*C+64))
    rw [Nat.cofinite_eq_atTop]
    filter_upwards [b,h.large.eventually (eventually_ge_atTop 1)] with n a l
    have p : 0 ≤ avg (φ n) :=
      intervalIntegral.integral_nonneg zero_le_one (fun _ _ => sq_nonneg _)
    rw [Real.norm_eq_abs,abs_of_nonneg p]
    simp only [avg,φ,div_pow,intervalIntegral.integral_div]
    change spread F (j n) / (w n)^2 ≤ _
    have hi : 0 < w n := by linarith
    rw [div_le_iff₀ (by positivity)]
    rw [show (3*C+64)*(1/w n)*(w n)^2 = (3*C+64)*w n by field_simp]
    linarith [c.spread_bound g (j n)]
  filter_upwards [ae_sum u (fun _ _ => sq_nonneg _) s] with x hx
  apply (tendsto_zero_iff_abs_tendsto_zero _).mpr
  simpa only [Function.comp_def,φ,Real.sqrt_sq_eq_abs,Real.sqrt_zero] using hx.sqrt

end
end Erdos332.Flux.Law

/-! ## Clock -/

/-! A sparse checkpoint sequence and the first, doubly gated channel. -/
namespace Erdos332.Flux.Law
open MeasureTheory Set intervalIntegral Filter Topology
open scoped Classical
set_option autoImplicit false
noncomputable section

def scale (ρ : ℕ → ℝ) (N : ℕ) := ∑ i ∈ Finset.range N, (ρ i)^3
def Diverges (ρ : ℕ → ℝ) := Tendsto (scale ρ) atTop atTop

def primary (q : ℕ → ℕ) (ρ : ℕ → ℝ) (i : ℕ) (x : ℝ) :=
  ρ i * doubleGate (q i) (ρ i) x

def weight (P : ℕ → Prop) (ρ : ℕ → ℝ) (J : ℕ) :=
  ∑ i ∈ Finset.range J, if P i then ρ i else 0

def Slow (q : ℕ → ℕ) (ρ : ℕ → ℝ) (α : ℝ) := Returns.Primary q ρ α

variable {q J : ℕ → ℕ} {ρ w : ℕ → ℝ}

theorem checkpoints (v : Tendsto w atTop atTop) :
    ∃ J : ℕ → ℕ, Tendsto J atTop atTop ∧ Fast (fun n => w (J n)) := by
  have a : ∀ n : ℕ, ∃ j ≥ n, (2:ℝ)^n ≤ w j := fun n =>
    ((eventually_ge_atTop n).and (v.eventually (eventually_ge_atTop ((2:ℝ)^n)))).exists
  choose j m l using a
  have t : Tendsto j atTop atTop :=
    tendsto_atTop_mono m tendsto_id
  refine ⟨j,t,v.comp t,Summable.of_nonneg_of_le (g:=fun i => 1/w (j i))
    (fun i => ?_) (fun i => ?_) (summable_geometric_of_lt_one
      (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num))⟩
  · have := l i
    exact div_nonneg zero_le_one ((by positivity : 0 ≤ (2:ℝ)^i).trans this)
  · rw [div_pow,one_pow]
    exact one_div_le_one_div_of_le (by positivity) (l i)

theorem Fast.negligible (h : Fast w) {f : ℕ → ℝ} {M : ℝ}
    (b : ∀ᶠ n in atTop, |f n| ≤ M) :
    Tendsto (fun n => f n / w n) atTop (𝓝 0) := by
  apply (tendsto_zero_iff_abs_tendsto_zero _).mpr
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (h.large.const_div_atTop M) (Eventually.of_forall fun _ => abs_nonneg _) ?_
  filter_upwards [b,h.large.eventually (eventually_ge_atTop 0)] with n a l
  simp only [Function.comp_apply,abs_div,abs_of_nonneg l]
  exact div_le_div_of_nonneg_right a l

theorem primary_value (q : ℕ → ℕ) (ρ : ℕ → ℝ) (α : ℝ) (n : ℕ) :
    observed (primary q ρ) n α = weight (Slow q ρ α) ρ n := by
  unfold observed weight
  apply Finset.sum_congr rfl
  intro i _
  simp only [primary,doubleGate,gate,pulse,Slow,Returns.Primary,Nat.cast_pow,
    mul_comm (↑(q i):ℝ) α,mul_comm ((↑(q i):ℝ)^2) α]
  split_ifs <;> simp_all

theorem primary_error (c : Cubic q) (e : Returns.Radii ρ) (r : ∀ i, ρ i ≤ 1/2)
    (n : ℕ) : |total (primary q ρ) n - 4*scale ρ n| ≤ 4 := by
  unfold total scale
  rw [Finset.mul_sum,← Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ i ∈ Finset.range n, 2 * (1/2:ℝ)^i := by
      refine Finset.sum_le_sum fun i _ => ?_
      have p : 0 < q i := by have := c.min i; omega
      have l := (e.1 i)
      have s : avg (primary q ρ i) = ρ i * avg (doubleGate (q i) (ρ i)) :=
        intervalIntegral.integral_const_mul _ _
      rw [s,show 4*(ρ i)^3=ρ i*(4*(ρ i)^2) by ring,← mul_sub,abs_mul,abs_of_pos l]
      apply (mul_le_of_le_one_left (abs_nonneg _) (by linarith [r i] : ρ i ≤ 1)).trans
      apply (double_mean p l.le (r i)).trans
      simpa only [← mul_div_assoc,mul_one] using mul_le_mul_of_nonneg_left (c.inverse i)
        (by norm_num : (0:ℝ) ≤ 2)
    _ ≤ 4 := by
      rw [← Finset.mul_sum]
      linarith [geom_sum_mul (1/2:ℝ) n,show 0 ≤ (1/2:ℝ)^n by positivity]

theorem primary_law (c : Cubic q) (e : Returns.Radii ρ) (r : ∀ i, ρ i ≤ 1/2)
    (h : Fast (fun n => scale ρ (J n))) :
    ∀ᵐ α ∂law, Tendsto (fun n => weight (Slow q ρ α) ρ (J n) / scale ρ (J n))
      atTop (𝓝 4) := by
  have z : ∀ i, Signal (primary q ρ i) (q i) := fun i =>
    (double_signal (by have := c.min i;omega) (r i)).scale (e.1 i).le (by linarith [r i])
  have b : ∀ᶠ n in atTop, total (primary q ρ) (J n) ≤ 8*scale ρ (J n) := by
    filter_upwards [h.large.eventually (eventually_ge_atTop 1)] with n l
    linarith [(abs_le.mp (primary_error c e r (J n))).2]
  have u := h.negligible (f:=fun n => total (primary q ρ) (J n)-4*scale ρ (J n))
    (Eventually.of_forall fun n => primary_error c e r (J n))
  filter_upwards [h.ae c z J b] with α hx
  have a := (hx.add u).add (tendsto_const_nhds (x:=(4:ℝ)))
  rw [zero_add,zero_add] at a
  apply a.congr'
  filter_upwards [h.large.eventually (eventually_gt_atTop 0)] with n l
  dsimp only [residual]
  rw [primary_value]
  field_simp
  ring

end
end Erdos332.Flux.Law

/-! ## Samples -/

/-! A calibrated detector. At each row, test one prescribed site,
which may vary with all the frozen data but not with the new angle. -/
namespace Erdos332.Flux.Law
open MeasureTheory Set intervalIntegral Filter Topology
open scoped Classical
set_option autoImplicit false
noncomputable section

def detector (P : ℕ → Prop) (r : ℕ → ℝ) (f : ℕ → ℕ) (i : ℕ) (x : ℝ) :=
  (if P i then (1:ℝ) else 0) * gate (f i) (r i) x
def hits (P : ℕ → Prop) (r : ℕ → ℝ) (f : ℕ → ℕ) (β : ℝ) (N : ℕ) : Finset ℕ :=
  (Finset.range N).filter fun i => P i ∧ Returns.Near (β * f i) 0 (r i)
def CountLaw (P : ℕ → Prop) (r : ℕ → ℝ) (f J : ℕ → ℕ) (w : ℕ → ℝ) (c β : ℝ) :=
  Tendsto (fun n => ((hits P r f β (J n)).card:ℝ) / w n) atTop (𝓝 (2*c))

def Rate (P : ℕ → Prop) (r : ℕ → ℝ) (J : ℕ → ℕ) (w : ℕ → ℝ) (c : ℝ) :=
  Tendsto (fun n => weight P r (J n) / w n) atTop (𝓝 c)

def prev (r : ℕ → ℝ) (i : ℕ) := r (i-1)

variable {q J f : ℕ → ℕ} {r w : ℕ → ℝ} {c : ℝ} {P : ℕ → Prop}

theorem mem_hits {β : ℝ} {i N : ℕ} :
    i ∈ hits P r f β N ↔ i < N ∧ P i ∧ Returns.Near (β * f i) 0 (r i) := by
  simp [hits]

theorem detector_value (P : ℕ → Prop) (r : ℕ → ℝ) (f : ℕ → ℕ) (β : ℝ) (N : ℕ) :
    observed (detector P r f) N β = ((hits P r f β N).card : ℝ) := by
  rw [observed,hits,← Finset.sum_boole]
  apply Finset.sum_congr rfl
  intro i _
  simp only [detector,gate,pulse,mul_comm (f i:ℝ) β]
  split_ifs <;> simp_all

theorem detector_mean (P : ℕ → Prop) (u : ∀ i, 0 ≤ r i)
    (h : ∀ i, r i ≤ 1/2) (p : ∀ i, 0 < f i) (N : ℕ) :
    total (detector P r f) N = 2*weight P r N := by
  rw [total,weight,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  let a := if P i then (1:ℝ) else 0
  have k : avg (detector P r f i) = a * avg (gate (f i) (r i)) :=
    intervalIntegral.integral_const_mul _ _
  rw [k,gate_mean (p i) (u i) (h i)]
  unfold a;split <;> simp

theorem prev_weight (P : ℕ → Prop) (e : Returns.Radii r) (n : ℕ) :
    |weight P (prev r) n - weight P r n| ≤ r 0 := by
  have all : ∀ i : ℕ, 0 ≤ weight P (prev r) i - weight P r i ∧
      weight P (prev r) i - weight P r i ≤ r 0-r (i-1) := by
    intro i
    induction i with
    | zero => simp [weight]
    | succ i h =>
      have x := e.2.1 (Nat.sub_le i 1)
      unfold weight at h ⊢
      rw [Finset.sum_range_succ,Finset.sum_range_succ,Nat.add_sub_cancel]
      unfold prev at *
      split <;> constructor <;> linarith
  rw [abs_of_nonneg (all n).1]
  exact (all n).2.trans (sub_le_self _ (e.1 _).le)

theorem Rate.backward (a : Rate P r J w c) (e : Returns.Radii r) (h : Fast w) :
    Rate P (prev r) J w c := by
  have b := h.negligible (f:=fun n => weight P (prev r) (J n)-weight P r (J n))
    (Eventually.of_forall fun n => prev_weight P e (J n))
  unfold Rate at *
  have d := b.add a
  simpa only [zero_add,sub_div,sub_add_cancel] using d

theorem sample_law (d : Cubic q) (e : ∀ i, 0 ≤ r i) (t : ∀ i, r i ≤ 1/2)
    (h : Fast w) (a : Rate P r J w c)
    (l : ∀ i, q i ≤ 2*f i) (u : ∀ i, f i ≤ 2*q i) :
    ∀ᵐ β ∂law, CountLaw P r f J w c β := by
  have p : ∀ i, 0 < f i := fun i => by have := d.min i;have := l i;omega
  have sig : ∀ i, Signal (detector P r f i) (q i) := fun i =>
    (gate_signal (by have := d.min i;omega) (l i) (u i) (t i)).scale
      (by split <;> norm_num) (by split <;> norm_num)
  unfold Rate at a
  have b : ∀ᶠ n in atTop, total (detector P r f) (J n) ≤ (2*(c+1))*w n := by
    filter_upwards [a.eventually (gt_mem_nhds (show c < c+1 by linarith)),
      h.large.eventually (eventually_gt_atTop 0)] with n z zn
    rw [detector_mean P e t p,mul_assoc]
    exact mul_le_mul_of_nonneg_left ((div_lt_iff₀ zn).mp z).le (by norm_num)
  filter_upwards [h.ae d sig J b] with β hx
  have eq := hx.add (a.const_mul 2)
  simpa only [CountLaw,residual,detector_value,detector_mean P e t p,zero_add,
    sub_div,← mul_div_assoc,sub_add_cancel] using eq

end
end Erdos332.Flux.Law

/-! ## Islands -/

/-! No difference profile is assumed. The second list may be gated on
any fixed subset of the natural numbers. -/
namespace Erdos332.Flux.Law
open MeasureTheory Set intervalIntegral Filter Topology
open scoped Classical
set_option autoImplicit false
noncomputable section

def carrier (B : Set ℕ) (L : ℕ) := ∀ n : ℕ, ∃ t ∈ B, n < t ∧ t ≤ n+L

def pilots (q : ℕ → ℕ) (P : ℕ → Prop) : Set ℕ :=
  {x | ∃ i, P i ∧ x = q i}

def ordinary (B : Set ℕ) (q : ℕ → ℕ) (ρ : ℕ → ℝ) (β : ℝ) : Set ℕ :=
  {x | q 0 ≤ x ∧ (∀ j, q j ≤ x → Returns.Near (β*x) 0 (ρ j)) ∧ x ∈ B}

def Alone (S : Set ℕ) (N H : ℕ) :=
  ∀ x ∈ S, ∀ y ∈ S, N ≤ x → x < y → y ≤ x+H → False

variable {q : ℕ → ℕ} {P : ℕ → Prop} {B S T : Set ℕ}
variable {ρ : ℕ → ℝ} {β : ℝ} {N H x y z : ℕ}

theorem generic : ∀ᵐ β ∂law, Returns.Aperiodic β := by
  apply ae_restrict_of_ae
  apply ae_iff.mpr
  apply Set.Countable.measure_zero
  have p := Set.countable_range (fun j : ℤ × ℕ => (j.1:ℝ) / j.2)
  apply p.mono
  intro b g
  simp only [mem_ofPred_eq,Returns.Aperiodic] at g
  push Not at g
  obtain ⟨d,h,m,w⟩ := g
  exact ⟨(m,d),((eq_div_iff (by positivity : (d:ℝ) ≠ 0)).mpr w).symm⟩

theorem ordinary_far (e : Returns.Radii ρ) (ap : Returns.Aperiodic β) :
    Returns.Far (ordinary B q ρ β) := by
  intro L
  have each : ∀ d ∈ Icc 1 L, ∀ᶠ j in atTop, ∀ x : ℕ, q j ≤ x →
      x ∈ ordinary B q ρ β → x+d ∉ ordinary B q ρ β := by
    intro d hd
    obtain ⟨r,l,h⟩ := Returns.away (ap d hd.1)
    filter_upwards [e.2.2.eventually (gt_mem_nhds (half_pos l))] with j j0
    intro x g a b
    obtain ⟨k,s⟩ := a.2.1 j g
    obtain ⟨m,t⟩ := b.2.1 j (by omega)
    have f := not_lt.mpr (h (m-k))
    rw [abs_lt] at s t
    apply f
    rw [abs_lt]
    push_cast at t ⊢
    constructor <;> linarith
  obtain ⟨j,h⟩ := ((eventually_all_finite (finite_Icc _ _)).mpr each).exists
  refine ⟨q j,?_⟩
  intro x a y b le lt
  by_contra! h'
  have k := h (y-x) ⟨by omega,by omega⟩ x le a
  rw [show x+(y-x)=y by omega] at k
  exact k b

theorem Alone.identical (a : Alone S N H) (p : x ∈ S) (r : y ∈ S)
    (u : N ≤ x) (v : N ≤ y) (l : x ≤ y+H) (d : y ≤ x+H) : x=y := by
  rcases lt_trichotomy x y with h|h|h
  · exact (a x p y r u h d).elim
  · exact h
  · exact (a y r x p v h l).elim

theorem solitary (f : Returns.Far S) (g : Returns.Far T) (D : ℕ) :
    ∃ B, Alone S B D ∧ Alone T B D := by
  obtain ⟨b,h⟩ := f D
  obtain ⟨c,k⟩ := g D
  exact ⟨b+c,fun x p y r u v => not_le.mpr (h x p y r (by omega) v),
    fun x p y r u v => not_le.mpr (k x p y r (by omega) v)⟩

theorem few (a : Alone S N H) (b : Alone T N H) {D : ℕ} (d : D ≤ H)
    (u : x ∈ S ∪ T) (v : y ∈ S ∪ T) (w : z ∈ S ∪ T)
    (l : N ≤ x) (m : x < y) (n : y < z) (r : z ≤ x+D) : False := by
  rcases u with h|h <;> rcases v with j|j <;> rcases w with k|k <;>
    first | exact a x h y j l m (by omega)
          | exact b x h y j l m (by omega)
          | exact a x h z k l (by omega) (by omega)
          | exact b x h z k l (by omega) (by omega)
          | exact a y j z k (by omega) n (by omega)
          | exact b y j z k (by omega) n (by omega)

theorem sparse (f : Returns.Far S) (g : Returns.Far T) (D : ℕ) :
    ∃ B, ∀ k, Sparse (marks (S ∪ T) k) B D := by
  obtain ⟨b,a,c⟩ := solitary f g D
  exact ⟨b,fun _ _ h _ j _ k => few a c le_rfl (mem_marks.mp h).2 (mem_marks.mp j).2
    (mem_marks.mp k).2⟩

end
end Erdos332.Flux.Law

/-! ## Pairs -/

/-! Convert a count of rows to a count of mergers of components.
The boundary exceptions cost at most N in the whole prefix. -/
namespace Erdos332.Flux.Law
open MeasureTheory Set intervalIntegral Filter Topology
open scoped Classical
set_option autoImplicit false
noncomputable section

def NearCell (p t s L : ℕ) :=
  (p+s < t ∧ t ≤ p+(s+L)) ∨ (t+s < p ∧ p ≤ t+(s+L))

def links (S T : Set ℕ) (N n s L : ℕ) :=
  (Finset.Icc N n).filter fun p => p ∈ S ∧ ∃ t ∈ T, N ≤ t ∧ t ≤ n ∧ NearCell p t s L

variable {S T : Set ℕ} {N n s i L p t : ℕ}

theorem mem_links :
    p ∈ links S T N n s L ↔ (N ≤ p ∧ p ≤ n) ∧ p ∈ S ∧
       ∃ t ∈ T, N ≤ t ∧ t ≤ n ∧ NearCell p t s L := by simp [links]

theorem near_loss (a : Alone S N (2*(s+(i+1)*L))) (b : Alone T N (2*(s+(i+1)*L)))
    (u : p ∈ S) (v : t ∈ T) (l : N ≤ p) (h : p ≤ n) (_k : N ≤ t) (w : t ≤ n)
    (r : p+(s+i*L)<t) (d : t ≤ p+(s+i*L+L)) :
    p ∈ losses (marks (S ∪ T) n) s L i := by
  apply Finset.mem_sdiff.mpr
  rw [in_ends,in_ends,Nat.succ_mul]
  refine ⟨⟨mem_marks.mpr ⟨h,Or.inl u⟩,?_⟩,?_⟩
  · intro y hy py
    by_contra! e
    have := (mem_marks.mp hy).2
    rw [Nat.succ_mul i L] at a b
    exact few a b le_rfl (Or.inl u) this (Or.inr v) l py (by omega) (by omega)
  · intro f
    have := f.2 t (mem_marks.mpr ⟨w,Or.inr v⟩) (by omega)
    omega

theorem lower_links (a : Alone S N (2*(s+(i+1)*L))) (b : Alone T N (2*(s+(i+1)*L)))
    (n : ℕ) : (links S T N n (s+i*L) L).card ≤ profile (marks (S ∪ T) n) s L i := by
  rw [count]
  let V := links S T N n (s+i*L) L
  have pick : ∀ p ∈ V, ∃ t ∈ T, N ≤ t ∧ t ≤ n ∧ NearCell p t (s+i*L) L :=
    fun _ e => (mem_links.mp e).2.2
  choose! f hf using pick
  apply Finset.card_le_card_of_injOn (fun p => min p (f p))
  · intro p e
    change min p (f p) ∈ losses (marks (S ∪ T) n) s L i
    obtain ⟨⟨l,h⟩,u,_⟩ := mem_links.mp e
    obtain ⟨v,k,w,g⟩ := hf p e
    rcases g with ⟨r,d⟩|⟨r,d⟩
    · rw [min_eq_left (by omega : p ≤ f p)]
      exact near_loss a b u v l h k w r d
    · rw [min_eq_right (by omega : f p ≤ p)]
      rw [Set.union_comm S]
      exact near_loss b a v u k w l h r d
  · intro p hp z hz u
    obtain ⟨⟨l,_⟩,c,_⟩ := mem_links.mp hp
    obtain ⟨⟨k,_⟩,d,_⟩ := mem_links.mp hz
    have r := (hf p hp).2.2.2
    have t := (hf z hz).2.2.2
    change min p (f p) = min z (f z) at u
    unfold NearCell at r t
    rw [Nat.succ_mul i L] at a
    exact a.identical c d l k (by omega) (by omega)

theorem upper_links (a : Alone S N (2*(s+(i+1)*L))) (b : Alone T N (2*(s+(i+1)*L)))
    (n : ℕ) : profile (marks (S ∪ T) n) s L i ≤
      N + (links S T N n (s+i*L) L).card := by
  rw [count]
  let U := losses (marks (S ∪ T) n) s L i
  let V := links S T N n (s+i*L) L
  have pick : ∀ x ∈ U \ Finset.range N, ∃ p ∈ V, ∃ t ∈ T,
      N ≤ t ∧ NearCell p t (s+i*L) L ∧ x=min p t := by
    intro x e
    obtain ⟨dx,ex⟩ := Finset.mem_sdiff.mp e
    have l := not_lt.mp (mt Finset.mem_range.mpr ex)
    obtain ⟨o,_,y,z,u,d⟩ := lost dx
    obtain ⟨z1,z2⟩ := mem_marks.mp z
    obtain ⟨x1,x2⟩ := mem_marks.mp o
    rw [Nat.succ_mul i L] at a b d
    have k : N ≤ y := by omega
    have m : x ≤ y := by omega
    have r : NearCell x y (s+i*L) L := Or.inl ⟨u,by omega⟩
    have r' : NearCell y x (s+i*L) L := Or.inr ⟨u,by omega⟩
    rcases x2 with c|c <;> rcases z2 with f|f
    · exact (a x c y f l (by omega) (by omega)).elim
    · exact ⟨x,mem_links.mpr ⟨⟨l,x1⟩,c,y,f,k,z1,r⟩,y,f,k,r,(min_eq_left m).symm⟩
    · exact ⟨y,mem_links.mpr ⟨⟨k,z1⟩,f,x,c,l,x1,r'⟩,x,c,l,r',(min_eq_right m).symm⟩
    · exact (b x c y f l (by omega) (by omega)).elim
  choose! f hf using pick
  have bound : (U \ Finset.range N).card ≤ V.card := by
    apply Finset.card_le_card_of_injOn f (fun p e => (hf p e).1)
    intro x hx y hy k
    obtain ⟨p,hp,l,r,xp⟩ := (hf x hx).2
    obtain ⟨z,hz,g,t,yz⟩ := (hf y hy).2
    rw [k] at r xp
    unfold NearCell at r t
    rw [Nat.succ_mul i L] at b
    have v := b.identical hp hz l g (by omega) (by omega)
    exact xp.trans ((congrArg (min (f y)) v).trans yz.symm)
  have c := Finset.card_sdiff_add_card_inter U (Finset.range N)
  have d : (U ∩ Finset.range N).card ≤ N :=
    (Finset.card_le_card Finset.inter_subset_right).trans (by simp)
  change U.card ≤ N+V.card
  omega

end
end Erdos332.Flux.Law

/-! ## Guide -/

/-! Two probes suffice for the lower bound. Their positions are selected
from the carrier before the second angle is drawn. They can change in
every row. None of the choices uses an entry of a difference set. -/
namespace Erdos332.Flux.Law
open MeasureTheory Set intervalIntegral Filter Topology
open scoped Classical
set_option autoImplicit false
noncomputable section

def clamp (v t : ℕ) : ℕ := if v ≤ 2*t ∧ t ≤ 2*v then t else v

theorem clamp_limits (v t : ℕ) : v ≤ 2*clamp v t ∧ clamp v t ≤ 2*v := by
  unfold clamp; split <;> omega

theorem clamp_fixed {v t D : ℕ} (a : 2*D ≤ v) (b : v ≤ t+D) (c : t ≤ v+D) :
    clamp v t=t := by unfold clamp; split <;> omega

def forward (q : ℕ → ℕ) (d i : ℕ) := clamp (q i) (q i+d)
def reverse (q : ℕ → ℕ) (d i : ℕ) := clamp (q i) (q i-d)

variable {q f g : ℕ → ℕ} {P : ℕ → Prop} {B : Set ℕ} {ρ : ℕ → ℝ} {β : ℝ}
variable {N n i s d L M x : ℕ}

structure Guide (q : ℕ → ℕ) (B : Set ℕ) (s L : ℕ) (f g : ℕ → ℕ) : Prop where
  fl : ∀ i, q i ≤ 2*f i ∧ f i ≤ 2*q i
  gl : ∀ i, q i ≤ 2*g i ∧ g i ≤ 2*q i
  right : ∀ i, 2*(s+L)+1 ≤ q i → f i ∈ B ∧ q i+s < f i ∧ f i ≤ q i+(s+L)
  left : ∀ i, 2*(s+L)+1 ≤ q i → g i ∈ B ∧ g i+s < q i ∧ q i ≤ g i+(s+L)

theorem carrier.select (h : carrier B L) (q : ℕ → ℕ) (s : ℕ) :
    ∃ f g, Guide q B s L f g := by
  choose t u v w using h
  refine ⟨fun i => clamp (q i) (t (q i+s)),fun i => clamp (q i) (t (q i-(s+L)-1)),
    fun _ => clamp_limits _ _,fun _ => clamp_limits _ _,?_,?_⟩
  · intro j a
    have := w (q j+s)
    have b := v (q j+s)
    rw [clamp_fixed (D:=s+L) (by omega) (by omega) (by omega)]
    exact ⟨u _,b,by omega⟩
  · intro j a
    have := w (q j-(s+L)-1)
    have b := v (q j-(s+L)-1)
    rw [clamp_fixed (D:=s+L) (by omega) (by omega) (by omega)]
    exact ⟨u _,by omega,by omega⟩

theorem found (c : Cubic q) (e : Returns.Radii ρ) (idx : i < n)
    (late : 2*d+1+N+q 0 ≤ q i) (l : q i ≤ x+d) (u : x ≤ q i+d)
    (b : x ∈ B) (a : Returns.Near (β*x) 0 (ρ i)) :
    x ∈ ordinary B q ρ β ∧ N ≤ x ∧ x ≤ q n-1 := by
  have v := c.twice i
  have r := c.mono.monotone (show i+1 ≤ n from idx)
  refine ⟨⟨by omega,?_,b⟩,by omega,by omega⟩
  intro j hj
  have t : j ≤ i := by
    by_contra! h
    have y := c.mono.monotone (show i+1 ≤ j from h)
    omega
  obtain ⟨k,g⟩ := a
  exact ⟨k,g.trans_le (e.2.1 t)⟩

theorem Guide.lower (a : Guide q B s L f g) (c : Cubic q) (e : Returns.Radii ρ)
    (b : Alone (ordinary B q ρ β) N (2*(s+L))) (P : ℕ → Prop)
    (M : ℕ) (w : 2*(s+L)+1+N+q 0 ≤ M) (n : ℕ) :
    (hits P ρ f β n).card + (hits P ρ g β n).card ≤
      (links (pilots q P) (ordinary B q ρ β) N (q n-1) s L).card + 2*M := by
  let V := links (pilots q P) (ordinary B q ρ β) N (q n-1) s L
  let R := hits P ρ f β n \ Finset.range M
  let U := hits P ρ g β n \ Finset.range M
  have big : ∀ i ≥ M, 2*(s+L)+1+N+q 0 ≤ q i := fun i k =>
    w.trans (k.trans (c.mono.id_le i))
  have rr : ∀ j ∈ R, q j ∈ V ∧ f j ∈ ordinary B q ρ β ∧ N ≤ f j ∧
      q j+s < f j ∧ f j ≤ q j+(s+L) := by
    intro j h
    obtain ⟨t,z⟩ := Finset.mem_sdiff.mp h
    obtain ⟨l,p,k⟩ := mem_hits.mp t
    have y := big j (not_lt.mp (mt Finset.mem_range.mpr z))
    obtain ⟨hb,v,r⟩ := a.right j (by omega)
    obtain ⟨o,w1,w2⟩ := found c e l y (by omega) r hb k
    have t' := c.mono l
    exact ⟨mem_links.mpr ⟨⟨by omega,by omega⟩,⟨j,p,rfl⟩,f j,o,w1,w2,Or.inl ⟨v,r⟩⟩,
      o,w1,v,r⟩
  have uu : ∀ j ∈ U, q j ∈ V ∧ g j ∈ ordinary B q ρ β ∧ N ≤ g j ∧
      g j+s < q j ∧ q j ≤ g j+(s+L) := by
    intro j h
    obtain ⟨t,z⟩ := Finset.mem_sdiff.mp h
    obtain ⟨l,p,k⟩ := mem_hits.mp t
    have y := big j (not_lt.mp (mt Finset.mem_range.mpr z))
    obtain ⟨hb,v,r⟩ := a.left j (by omega)
    obtain ⟨o,w1,w2⟩ := found c e l y r (by omega) hb k
    have t' := c.mono l
    exact ⟨mem_links.mpr ⟨⟨by omega,by omega⟩,⟨j,p,rfl⟩,g j,o,w1,w2,Or.inr ⟨v,r⟩⟩,
      o,w1,v,r⟩
  have dis : Disjoint R U := by
    intro W r u j h
    obtain ⟨_,v,l,y,z⟩ := rr j (r h)
    obtain ⟨_,v',l',y',z'⟩ := uu j (u h)
    exact (b _ v' _ v l' (by omega) (by omega)).elim
  have d : R.card+U.card ≤ V.card := by
    rw [← Finset.card_union_of_disjoint dis]
    apply Finset.card_le_card_of_injOn q _ (c.mono.injective.injOn)
    intro j h
    exact (Finset.mem_union.mp h).elim (fun k => (rr j k).1) (fun k => (uu j k).1)
  have tail : ∀ A : Finset ℕ, A.card ≤ (A \ Finset.range M).card + M := by
    intro A
    have := Finset.card_sdiff_add_card_inter A (Finset.range M)
    have t : (A ∩ Finset.range M).card ≤ M :=
      (Finset.card_le_card Finset.inter_subset_right).trans (by simp)
    omega
  change _ ≤ V.card + 2*M
  have r : (hits P ρ f β n).card ≤ R.card + M := tail _
  have u : (hits P ρ g β n).card ≤ U.card + M := tail _
  omega

end
end Erdos332.Flux.Law

/-! ## Ceiling -/

/-! The upper estimate ignores the carrier altogether. -/
namespace Erdos332.Flux.Law
open MeasureTheory Set intervalIntegral Filter Topology
open scoped Classical
set_option autoImplicit false
noncomputable section

variable {q : ℕ → ℕ} {P : ℕ → Prop} {B : Set ℕ} {ρ : ℕ → ℝ} {β : ℝ}
variable {N n i s d L M x : ℕ}

def upperCandidates (q : ℕ → ℕ) (P : ℕ → Prop) (ρ : ℕ → ℝ) (β : ℝ)
    (n d : ℕ) := hits P (prev ρ) (forward q d) β n ∪ hits P (prev ρ) (reverse q d) β n

theorem upper_links_count (c : Cubic q) (large : 2*(s+L)+1 ≤ N) (P : ℕ → Prop)
    (B : Set ℕ) (ρ : ℕ → ℝ) (β : ℝ) (n : ℕ) :
    (links (pilots q P) (ordinary B q ρ β) N (q n-1) s L).card ≤
    ∑ d ∈ Finset.range L, ((hits P (prev ρ) (forward q (s+d+1)) β n).card +
                          (hits P (prev ρ) (reverse q (s+d+1)) β n).card) := by
  let W := (Finset.range L).biUnion fun d => upperCandidates q P ρ β n (s+d+1)
  have st : links (pilots q P) (ordinary B q ρ β) N (q n-1) s L ⊆ W.image q := by
    intro p hp
    obtain ⟨⟨a,b⟩,⟨j,e,rfl⟩,y,u,_,_,r⟩ := mem_links.mp hp
    have jn : j < n := c.mono.lt_iff_lt.mp (by have := c.min n;omega)
    have v : q (j-1) ≤ y := by
      cases j with
      | zero => exact u.1
      | succ k =>
        have t := c.twice k
        rw [Nat.add_sub_cancel]
        unfold NearCell at r
        omega
    have w : Returns.Near (β*y) 0 (prev ρ j) := u.2.1 (j-1) v
    refine Finset.mem_image.mpr ⟨j,Finset.mem_biUnion.mpr ?_,rfl⟩
    rcases r with ⟨l,h⟩|⟨l,h⟩
    · let d := y - q j - s - 1
      have t : s+d+1+q j=y := by dsimp [d];omega
      refine ⟨d,Finset.mem_range.mpr (by omega),Finset.mem_union.mpr
        (Or.inl (mem_hits.mpr ⟨jn,e,?_⟩))⟩
      rw [forward,clamp_fixed (D:=s+L) (by omega) (by omega) (by omega),
        show q j + (s+d+1)=y by omega]
      exact w
    · let d := q j - y - s - 1
      have t : s+d+1+y=q j := by dsimp [d];omega
      refine ⟨d,Finset.mem_range.mpr (by omega),Finset.mem_union.mpr
        (Or.inr (mem_hits.mpr ⟨jn,e,?_⟩))⟩
      rw [reverse,clamp_fixed (D:=s+L) (by omega) (by omega) (by omega),
        show q j - (s+d+1)=y by omega]
      exact w
  apply ((Finset.card_le_card st).trans Finset.card_image_le).trans
  apply Finset.card_biUnion_le.trans
  exact Finset.sum_le_sum fun _ _ => Finset.card_union_le _ _

theorem pilots_far (c : Cubic q) (P : ℕ → Prop) : Returns.Far (pilots q P) := by
  intro L
  obtain ⟨k,g⟩ := Returns.clock_far c.clock L
  exact ⟨k,fun x p y w => g x (by obtain ⟨i,_,rfl⟩ := p;exact ⟨i,rfl⟩)
    y (by obtain ⟨i,_,rfl⟩ := w;exact ⟨i,rfl⟩)⟩

def source (q : ℕ → ℕ) (P : ℕ → Prop) (B : Set ℕ) (ρ : ℕ → ℝ) (β : ℝ) :=
  pilots q P ∪ ordinary B q ρ β

def readout (q : ℕ → ℕ) (A : Set ℕ) (s L i j : ℕ) :=
  profile (marks A (q j-1)) s L i

theorem bracket (c : Cubic q) (e : Returns.Radii ρ) (ap : Returns.Aperiodic β)
    (P : ℕ → Prop) {f g : ℕ → ℕ}
    (a : Guide q B (s+i*L) L f g) :
    ∃ C : ℕ, ∀ n : ℕ,
    (hits P ρ f β n).card + (hits P ρ g β n).card ≤
      readout q (source q P B ρ β) s L i n + C ∧
    readout q (source q P B ρ β) s L i n ≤ C +
      ∑ d ∈ Finset.range L, ((hits P (prev ρ) (forward q (s+i*L+d+1)) β n).card +
                (hits P (prev ρ) (reverse q (s+i*L+d+1)) β n).card) := by
  obtain ⟨b,h,u⟩ := solitary (pilots_far c P) (ordinary_far (q:=q) (B:=B) e ap)
    (2*(s+(i+1)*L))
  let N := b+2*(s+i*L+L)+1
  let M := 2*(s+i*L+L)+1+N+q 0
  have v : b ≤ N := by unfold N;omega
  have x : Alone (pilots q P) N (2*(s+(i+1)*L)) := fun l w y z r =>
    h l w y z (v.trans r)
  have y : Alone (ordinary B q ρ β) N (2*(s+(i+1)*L)) := fun l w y z r =>
    u l w y z (v.trans r)
  have y' : Alone (ordinary B q ρ β) N (2*(s+i*L+L)) := by
    rwa [Nat.succ_mul i L,← Nat.add_assoc] at y
  refine ⟨N+2*M,?_⟩
  intro n
  unfold readout source
  constructor
  · have l := a.lower c e y' P M le_rfl n
    have d := lower_links x y (q n-1)
    omega
  · have l := upper_links x y (q n-1)
    have d := upper_links_count (s:=s+i*L) (L:=L) (N:=N) c
      (by dsimp [N];omega) P B ρ β n
    omega

end
end Erdos332.Flux.Law

/-! ## Balance -/

/-! No limiting distribution of individual offsets is required.
The lower statistic samples only two sites per row, chosen before β.
The upper one omits every carrier constraint. -/
namespace Erdos332.Flux.Law
open MeasureTheory Set intervalIntegral Filter Topology
open scoped Classical
set_option autoImplicit false
noncomputable section

def Balanced (q J : ℕ → ℕ) (A : Set ℕ) (L : ℕ) (w : ℕ → ℝ) (c : ℝ) :=
  ∀ s i : ℕ, ∀ l u : ℝ, l < 4*c → 4*c*L < u → ∀ᶠ n in atTop,
    l * w n ≤ readout q A s L i (J n) ∧ (readout q A s L i (J n):ℝ) ≤ u * w n

variable {q J : ℕ → ℕ} {P : ℕ → Prop} {B : Set ℕ} {ρ w : ℕ → ℝ} {β c : ℝ}
variable {s i L : ℕ}

theorem fit_law (d : Cubic q) (e : Returns.Radii ρ) (r : ∀ i, ρ i ≤ 1/2)
    (h : Fast w) (a : Rate P ρ J w c) :
    ∀ᵐ β ∂law, ∀ t, CountLaw P (prev ρ) (forward q t) J w c β ∧
                         CountLaw P (prev ρ) (reverse q t) J w c β := by
  apply ae_all_iff.mpr
  intro t
  have p : ∀ i, 0 ≤ prev ρ i := fun i => (e.1 (i-1)).le
  have u : ∀ i, prev ρ i ≤ 1/2 := fun _ => r _
  refine Eventually.and (sample_law d p u h (a.backward e h) ?_ ?_)
    (sample_law d p u h (a.backward e h) ?_ ?_)
  all_goals intro j; first | exact (clamp_limits _ _).1 | exact (clamp_limits _ _).2

theorem upper_total (d : ∀ t, CountLaw P (prev ρ) (forward q t) J w c β ∧
                         CountLaw P (prev ρ) (reverse q t) J w c β) (s L : ℕ) :
    Tendsto (fun n => ((∑ k ∈ Finset.range L,
      ((hits P (prev ρ) (forward q (s+k+1)) β (J n)).card +
      (hits P (prev ρ) (reverse q (s+k+1)) β (J n)).card) : ℕ) : ℝ) / w n)
        atTop (𝓝 (4*c*L)) := by
  let f (k n : ℕ) := ((hits P (prev ρ) (forward q (s+k+1)) β (J n)).card : ℝ)/w n +
    ((hits P (prev ρ) (reverse q (s+k+1)) β (J n)).card : ℝ)/w n
  have t := tendsto_finsetSum (s:=Finset.range L) (f:=f) (a:=fun _ => 2*c+2*c)
    (fun k _ => Filter.Tendsto.add (d (s+k+1)).1 (d (s+k+1)).2)
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,show L*(2*c+2*c)=4*c*L by ring] at t
  simpa only [Nat.cast_sum,Nat.cast_add,Finset.sum_div,add_div,f] using t

theorem balance (d : Cubic q) (e : Returns.Radii ρ) (r : ∀ i, ρ i ≤ 1/2)
    (h : Fast w) (a : Rate P ρ J w c) (b : carrier B L) :
    ∀ᵐ β ∂law, Balanced q J (source q P B ρ β) L w c := by
  unfold Balanced
  apply ae_all_iff.mpr
  intro z
  apply ae_all_iff.mpr
  intro j
  obtain ⟨f,g,v⟩ := b.select q (z+j*L)
  have fLaw := sample_law d (fun i => (e.1 i).le) r h a
    (f:=f) (fun i => (v.fl i).1) (fun i => (v.fl i).2)
  have gLaw := sample_law d (fun i => (e.1 i).le) r h a
    (f:=g) (fun i => (v.gl i).1) (fun i => (v.gl i).2)
  filter_upwards [generic,fLaw,gLaw,fit_law d e r h a] with y ap y1 y2 all
  obtain ⟨C,E⟩ := bracket (s:=z) (i:=j) d e ap P v
  have co := h.large.const_div_atTop (C:ℝ)
  have lo := (Filter.Tendsto.add y1 y2).sub co
  have hi := co.add (upper_total all (z+j*L) L)
  rw [show 2*c+2*c-0=4*c by ring] at lo
  rw [zero_add] at hi
  intro l u h1 h2
  filter_upwards [lo.eventually_const_lt h1,hi.eventually_lt_const h2,
     h.large.eventually (eventually_gt_atTop 0)] with n nl nu np
  obtain ⟨a1,a2⟩ := E (J n)
  rw [← add_div,← sub_div,lt_div_iff₀ np] at nl
  rw [← add_div,div_lt_iff₀ np] at nu
  constructor
  · exact nl.le.trans (sub_le_iff_le_add.mpr (by exact_mod_cast a1))
  · exact le_trans (by exact_mod_cast a2) nu.le

end
end Erdos332.Flux.Law

/-! ## Margin -/

/-! The numerical slack survives rounding the cap to an integer.
Every error count is the size of the symmetric difference on a prefix. -/
namespace Erdos332.Flux.Law
open MeasureTheory Set intervalIntegral Filter Topology
open scoped Classical
set_option autoImplicit false
noncomputable section

def damage (q : ℕ → ℕ) (X A : Set ℕ) (j : ℕ) :=
  (edits (marks X (q j-1)) (marks A (q j-1))).card

def Budget (q : ℕ → ℕ) (X A : Set ℕ) (v : ℕ → ℝ) (K : ℝ) :=
  ∀ᶠ j in atTop, (damage q X A j:ℝ) ≤ K * v j

variable {q J : ℕ → ℕ} {w v : ℕ → ℝ} {β c K : ℝ}
variable {s i L m k : ℕ} {X A : Set ℕ}

theorem room (hm : 0 < m) (pos : 0 ≤ K) (lt : K < 4*c*m) (L : ℕ) :
    ∃ t u : ℝ, 0 < t ∧ t < 4*c ∧ 4*c*L < u ∧ K < m*t ∧
       u+2*K < (L+2*(m:ℝ))*t := by
  have p : 0 < (m:ℝ) := by exact_mod_cast hm
  have e : 0 < (L:ℝ)+2*m := by positivity
  have a : max (K/m) ((4*c*L+2*K)/(L+2*(m:ℝ))) < 4*c := by
    rw [max_lt_iff,div_lt_iff₀ p,div_lt_iff₀ e]
    exact ⟨lt,by linarith⟩
  obtain ⟨t,h,g⟩ := exists_between a
  obtain ⟨r,z⟩ := max_lt_iff.mp h
  have u := (div_lt_iff₀ e).mp z
  obtain ⟨y,d,f⟩ := exists_between (show 4*c*L < (L+2*(m:ℝ))*t-2*K by linarith)
  exact ⟨t,y,lt_of_le_of_lt (div_nonneg pos p.le) r,g,d,
     by linarith [(div_lt_iff₀ p).mp r],by linarith⟩

theorem floor_budget (S T : Finset ℕ) (B : ℕ) {t u W : ℝ} (n : 0 < W)
    (mid : 0 < t) (cap : (edits S T).card ≤ K * W)
    (a : ((B:ℝ)+2*k*m+m)/(m*t-K) < W) (p : K < m*t)
    (b : (L+2*(m:ℝ))/((L+2*(m:ℝ))*t-(u+2*K)) < W)
    (r : u+2*K < (L+2*(m:ℝ))*t)
    (d : ∀ i < k+m, t*W ≤ (profile S s L i:ℝ) ∧ (profile S s L i:ℝ) ≤ u*W) :
    (∀ i < k+m, ⌊t*W⌋₊ ≤ profile S s L i) ∧
    (∀ i < k+m, profile S s L i + 2*(edits S T).card ≤ (L+2*m)*⌊t*W⌋₊) ∧
    B+(edits S T).card+2*k*m < m*⌊t*W⌋₊ := by
  have lo := Nat.floor_le (mul_pos mid n).le
  have hi := Nat.lt_floor_add_one (t*W)
  refine ⟨fun i e => ?_,fun i e => ?_,?_⟩
  · exact_mod_cast lo.trans (d i e).1
  · have g := (div_lt_iff₀ (sub_pos.mpr r)).mp b
    have hh := mul_le_mul_of_nonneg_left hi.le (by positivity : 0 ≤ (L:ℝ)+2*m)
    have step : (profile S s L i:ℝ) + 2*(edits S T).card ≤
        (L+2*(m:ℝ))*(⌊t*W⌋₊:ℝ) := by linarith [(d i e).2]
    exact_mod_cast step
  · have g := (div_lt_iff₀ (sub_pos.mpr p)).mp a
    have step : (B:ℝ)+(edits S T).card+2*k*m < (m:ℝ)*⌊t*W⌋₊ := by
      linarith [mul_le_mul_of_nonneg_left hi.le (Nat.cast_nonneg (α:=ℝ) m)]
    exact_mod_cast step

theorem Balanced.edited (g : Balanced q J X L w c) (l : 0 < L)
    (sparseX : ∀ D, ∃ B, ∀ n, Sparse (marks X n) B D) (h : Fast w)
    (m0 : 0 < m) (p : 0 ≤ K) (b : K < 4*c*m)
    (er : ∀ᶠ n in atTop, (damage q X A (J n):ℝ) ≤ K*w n) :
    Test A L m := by
  obtain ⟨t,u,f,a,d,kt,ut⟩ := room m0 p b L
  apply robustness l m0
  intro z _ k
  obtain ⟨B,hB⟩ := sparseX (2*(z+(k+m)*L))
  have all : ∀ᶠ n in atTop, ∀ i ∈ Finset.range (k+m),
      t*w n ≤ (readout q X z L i (J n):ℝ) ∧
      (readout q X z L i (J n):ℝ) ≤ u*w n :=
    (eventually_all_finite (Finset.range (k+m)).finite_toSet).mpr fun i _ => g z i t u a d
  have x := h.large.eventually (eventually_gt_atTop (((B:ℝ)+2*k*m+m)/(m*t-K)))
  have y := h.large.eventually (eventually_gt_atTop ((L+2*(m:ℝ))/((L+2*(m:ℝ))*t-(u+2*K))))
  obtain ⟨n,nd,hs,en,an,bn⟩ :=
    ((h.large.eventually (eventually_gt_atTop 0)).and (all.and (er.and (x.and y)))).exists
  refine ⟨q (J n)-1,⌊t*w n⌋₊,B,marks X (q (J n)-1),hB _,?_⟩
  exact floor_budget _ _ _ nd f en an kt bn ut (fun i a => hs i (Finset.mem_range.mpr a))

end
end Erdos332.Flux.Law

/-! ## Orbit -/

/-! The two normalizations. In the first theorem the primary list and
the carrier are arbitrary, fixed before β. The second specializes to
the samples of RETURNS at delay zero. -/
namespace Erdos332.Flux.Law
open MeasureTheory Set intervalIntegral Filter Topology
open scoped Classical
set_option autoImplicit false
noncomputable section

def Robust (q : ℕ → ℕ) (X : Set ℕ) (L : ℕ) (v : ℕ → ℝ) (rate : ℝ) :=
  ∀ m : ℕ, 0 < m → ∀ K : ℝ, 0 ≤ K → K < rate*m →
    ∀ A : Set ℕ, Budget q X A v K → Test A L m

def arc (a : ℝ) : Set ℕ := {n | Returns.Near (a*(n:ℝ)^2) (1/2) (1/16)}

variable {q J : ℕ → ℕ} {P : ℕ → Prop} {B : Set ℕ}
variable {ρ v : ℕ → ℝ} {a c : ℝ} {L : ℕ}

theorem robust_law (d : Cubic q) (e : Returns.Radii ρ) (r : ∀ i, ρ i ≤ 1/2)
    (j : Tendsto J atTop atTop) (h : Fast (fun n => v (J n)))
    (a : Rate P ρ J (fun n => v (J n)) c) (l : 0 < L) (b : carrier B L) :
    ∀ᵐ β ∂law, Robust q (source q P B ρ β) L v (4*c) := by
  filter_upwards [generic,balance d e r h a b] with y ap g
  intro m hm K p z A u
  exact g.edited l (sparse (pilots_far d P) (ordinary_far e ap)) h hm p z (j.eventually u)

theorem weight_law (d : Cubic q) (e : Returns.Radii ρ) (r : ∀ i, ρ i ≤ 1/2)
    (inf : Tendsto (weight P ρ) atTop atTop) (l : 0 < L) (b : carrier B L) :
    ∀ᵐ β ∂law, Robust q (source q P B ρ β) L (weight P ρ) 4 := by
  obtain ⟨j,t,h⟩ := checkpoints inf
  have law : Rate P ρ j (fun n => weight P ρ (j n)) 1 := by
    apply tendsto_const_nhds.congr'
    filter_upwards [h.large.eventually (eventually_gt_atTop 0)] with n k
    exact (div_self k.ne').symm
  simpa only [mul_one] using robust_law d e r t h law l b

theorem cube_law (d : Cubic q) (e : Returns.Radii ρ) (r : ∀ i, ρ i ≤ 1/2)
    (inf : Diverges ρ) (L : ℕ) (l : 0 < L) :
    ∀ᵐ α ∂law, ∀ B : Set ℕ, carrier B L →
      ∀ᵐ β ∂law, Robust q (source q (Slow q ρ α) B ρ β) L (scale ρ) 16 := by
  obtain ⟨j,t,h⟩ := checkpoints inf
  filter_upwards [primary_law d e r h] with z p
  intro S s
  rw [show (16:ℝ)=4*4 by norm_num]
  exact robust_law d e r t h p l s

theorem carrier47 (h : Returns.Band a) : carrier (arc a) 47 := by
  intro n
  obtain ⟨t,m,l,u⟩ := Returns.forty_seven h ((n:ℤ)+1)
  have e : (t.toNat:ℤ)=t := by omega
  have f : (t.toNat:ℝ)=t := by exact_mod_cast e
  refine ⟨t.toNat,?_,by omega,by omega⟩
  change Returns.Near (a*(t.toNat:ℝ)^2) (1/2) (1/16)
  rw [f];exact m

theorem zero_delay (q : ℕ → ℕ) (ρ : ℕ → ℝ) (a b : ℝ) :
    source q (Slow q ρ a) (arc a) ρ b = Returns.Sample q ρ a b 0 := by
  ext x
  simp [source,Slow,arc,pilots,ordinary,Returns.Sample,Returns.Regular]

theorem bounded_orbit (d : Cubic q) (e : Returns.Radii ρ) (r : ∀ i, ρ i ≤ 1/2)
    (inf : Diverges ρ) :
    ∀ᵐ α ∂law, Returns.Band α →
      ∀ᵐ β ∂law, Robust q (Returns.Sample q ρ α β 0) 47 (scale ρ) 16 := by
  filter_upwards [cube_law d e r inf 47 (by decide)] with a p
  intro ha
  simpa only [zero_delay] using p _ (carrier47 ha)

end
end Erdos332.Flux.Law

/-! ## Tail -/

/-! No assumption on the initial size of the radii. Removing an initial
segment of the clock changes the source and its normalization by bounded amounts. -/
namespace Erdos332.Flux.Law
open MeasureTheory Set intervalIntegral Filter Topology
open scoped Classical
set_option autoImplicit false
noncomputable section

def skip {α : Type} (f : ℕ → α) (t i : ℕ) := f (t+i)

variable {q : ℕ → ℕ} {P : ℕ → Prop} {B X Y A : Set ℕ}
variable {ρ v : ℕ → ℝ} {a c K U : ℝ} {L t : ℕ}

theorem shift (t : ℕ) : Tendsto (fun n => t+n) atTop atTop := by
  simpa only [add_comm t] using tendsto_add_atTop_nat t

theorem skip_clock (d : Cubic q) (t : ℕ) : Cubic (skip q t) :=
  ⟨by simpa [skip] using d.min t,fun i => by
    simpa only [skip,← Nat.add_assoc] using d.next (t+i)⟩

theorem skip_radii (e : Returns.Radii ρ) (t : ℕ) : Returns.Radii (skip ρ t) :=
  ⟨fun _ => e.1 _,fun _ _ h => e.2.1 (Nat.add_le_add_left h t),e.2.2.comp (shift t)⟩

theorem skip_inf (h : Tendsto v atTop atTop) {f : ℕ → ℝ} {C : ℝ}
    (m : ∀ i, v (t+i) = C + f i) : Tendsto f atTop atTop := by
  apply (tendsto_atTop_add_const_right atTop (-C) (h.comp (shift t))).congr
  intro i
  simp only [Function.comp_apply,m];ring

theorem tail_source (d : Cubic q) (e : Returns.Radii ρ) (t : ℕ)
    (P : ℕ → Prop) (B : Set ℕ) (β : ℝ) (x : ℕ) (l : q t ≤ x) :
    x ∈ source (skip q t) (skip P t) B (skip ρ t) β ↔ x ∈ source q P B ρ β := by
  have em : x ∈ pilots (skip q t) (skip P t) ↔ x ∈ pilots q P := by
    constructor
    · rintro ⟨j,f,r⟩
      exact ⟨t+j,f,r⟩
    rintro ⟨j,f,rfl⟩
    have z := d.mono.le_iff_le.mp l
    exact ⟨j-t,by simpa [skip,Nat.add_sub_cancel' z],by simp [skip,Nat.add_sub_cancel' z]⟩
  have eo : x ∈ ordinary B (skip q t) (skip ρ t) β ↔ x ∈ ordinary B q ρ β := by
    constructor
    · rintro ⟨_,u,f⟩
      refine ⟨(d.mono.monotone (Nat.zero_le t)).trans l,?_,f⟩
      intro i g
      rcases le_total t i with b|b
      · simpa only [skip,Nat.add_sub_cancel' b] using u (i-t)
          (by simpa only [skip,Nat.add_sub_cancel' b] using g)
      · obtain ⟨k,w⟩ := u 0 (by simpa [skip] using l)
        exact ⟨k,w.trans_le (e.2.1 (by simpa using b : i ≤ t+0))⟩
    rintro ⟨_,u,f⟩
    exact ⟨by simpa [skip] using l,fun j => u (t+j),f⟩
  simp only [source,mem_union,em,eo]

theorem damage_tail (s : ∀ x ≥ t, x ∈ X ↔ x ∈ Y) (A : Set ℕ) (n : ℕ) :
    (edits (marks X n) (marks A n)).card ≤
    (edits (marks Y n) (marks A n)).card + t := by
  have sub : edits (marks X n) (marks A n) ⊆
      edits (marks Y n) (marks A n) ∪ Finset.range t := by
    intro x h
    by_cases v : x < t
    · exact Finset.mem_union.mpr (Or.inr (Finset.mem_range.mpr v))
    apply Finset.mem_union.mpr
    left
    simpa only [edits,Finset.mem_union,Finset.mem_sdiff,mem_marks,s x (by omega)] using h
  exact (Finset.card_le_card sub).trans
    ((Finset.card_union_le _ _).trans (by rw [Finset.card_range]))

theorem robust_tail {w : ℕ → ℝ} {z : ℕ} {C : ℝ}
    (a : ∀ i, v (t+i)=C+w i) (h : Tendsto w atTop atTop)
    (s : ∀ x ≥ z, x ∈ X ↔ x ∈ Y) (g : Robust (skip q t) X L w U) :
    Robust q Y L v U := by
  intro m p K l u A b
  obtain ⟨R,k,wk⟩ := exists_between u
  apply g m p R (l.trans k.le) wk
  filter_upwards [(shift t).eventually b,
    h.eventually (eventually_gt_atTop ((K*C+z)/(R-K)))] with j e d
  have r : damage (skip q t) X A j ≤ damage q Y A (t+j) + z := damage_tail s A _
  have f : (damage (skip q t) X A j:ℝ) ≤ damage q Y A (t+j) + (z:ℝ) := by exact_mod_cast r
  change (damage q Y A (t+j):ℝ) ≤ K * v (t+j) at e
  rw [a] at e
  linarith [(div_lt_iff₀ (sub_pos.mpr k)).mp d]

theorem all_weights (d : Cubic q) (e : Returns.Radii ρ)
    (inf : Tendsto (weight P ρ) atTop atTop) (l : 0 < L) (b : carrier B L) :
    ∀ᵐ β ∂law, Robust q (source q P B ρ β) L (weight P ρ) 4 := by
  obtain ⟨t,r⟩ := (e.2.2.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2))).exists
  have y : ∀ i, skip ρ t i ≤ 1/2 := fun _ => (e.2.1 (Nat.le_add_right _ _)).trans r.le
  have a : ∀ i, weight P ρ (t+i)=weight P ρ t + weight (skip P t) (skip ρ t) i := by
    intro i
    simp only [weight,Finset.sum_range_add,skip]
    rfl
  have z := skip_inf inf a
  filter_upwards [weight_law (skip_clock d t) (skip_radii e t) y z l b] with β g
  exact robust_tail a z (tail_source d e t P B β) g

theorem every_series (d : Cubic q) (e : Returns.Radii ρ) (inf : Diverges ρ)
    (L : ℕ) (l : 0 < L) :
    ∀ᵐ α ∂law, ∀ B : Set ℕ, carrier B L →
      ∀ᵐ β ∂law, Robust q (source q (Slow q ρ α) B ρ β) L (scale ρ) 16 := by
  obtain ⟨t,r⟩ := (e.2.2.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2))).exists
  have y : ∀ i, skip ρ t i ≤ 1/2 := fun _ => (e.2.1 (Nat.le_add_right _ _)).trans r.le
  have a : ∀ i, scale ρ (t+i)=scale ρ t + scale (skip ρ t) i := by
    intro i; simp only [scale,Finset.sum_range_add,skip]
  have z := skip_inf inf a
  filter_upwards [cube_law (skip_clock d t) (skip_radii e t) y z L l] with α k
  intro S s
  filter_upwards [k S s] with β g
  exact robust_tail a z (tail_source d e t (Slow q ρ α) S β) g

theorem undelayed (d : Cubic q) (e : Returns.Radii ρ) (inf : Diverges ρ) :
    ∀ᵐ α ∂law, Returns.Band α →
      ∀ᵐ β ∂law, Robust q (Returns.Sample q ρ α β 0) 47 (scale ρ) 16 := by
  filter_upwards [every_series d e inf 47 (by decide)] with a p
  intro ha
  simpa only [zero_delay] using p _ (carrier47 ha)

end
end Erdos332.Flux.Law

/-! ## Distinct -/

/-! The condition is not determined by the recurring differences.
The exceptional null set in the metric statement really is necessary. -/
namespace Erdos332.Flux.Law
open MeasureTheory Set intervalIntegral Filter Topology
open scoped Classical
set_option autoImplicit false
noncomputable section

variable {q : ℕ → ℕ} {ρ v : ℕ → ℝ} {a c : ℝ} {L : ℕ} {A : Set ℕ}

theorem Robust.base (r : Robust q A L v c) (h : 0 < c) : Test A L 1 := by
  refine r 1 (by decide) 0 le_rfl (by simpa) A ?_
  exact Eventually.of_forall fun j => by simp [damage,edits]

theorem divergent_pass (d : Cubic q) (e : Returns.Radii ρ) (inf : Diverges ρ) :
    ∀ᵐ α ∂law, Returns.Band α →
      ∀ᵐ β ∂law, Test (Returns.Sample q ρ α β 0) 47 1 ∧
        ∀ z : ℤ, ∃ d ∈ D_A (Returns.Sample q ρ α β 0), z ≤ d ∧ d < z+47 := by
  filter_upwards [undelayed d e inf] with α h
  intro b
  filter_upwards [h b] with β g
  have t := g.base (by norm_num)
  exact ⟨t,by simpa using t.width⟩

theorem univ_fails : ¬Pass Set.univ := by
  rintro ⟨L,m,p⟩
  obtain ⟨N,H,b,t⟩ := p.2.2 0 p.1 1
  have sub : Finset.Ico 1 (1+m) ⊆ Finset.range H :=
    fun z hz => Finset.mem_range.mpr (by have := t.1;have := (Finset.mem_Ico.mp hz).2;omega)
  obtain ⟨i,hi,h⟩ := t.many sub (by simp)
  have f : 1 ≤ i*L := by
    have := (Finset.mem_Ico.mp hi).1
    exact Nat.mul_pos this p.1
  rw [count] at h
  obtain ⟨z,hz⟩ := Finset.card_pos.mp (lt_trans Nat.zero_lt_one h)
  obtain ⟨_,w,u,hu,lz,_⟩ := lost hz
  have := (mem_marks.mp hu).1
  have := w (z+1) (mem_marks.mpr ⟨by omega,Set.mem_univ _⟩) (by omega)
  omega

theorem universal_D : D_A Set.univ = Set.univ := by
  ext d
  simp only [Set.mem_univ,iff_true,mem_iff]
  intro n
  exact ⟨n+d.toNat,n+(-d).toNat,trivial,trivial,by omega,by omega,by omega⟩

theorem law_exists {p : ℝ → Prop} (h : ∀ᵐ x ∂law, p x) : ∃ x, p x := by
  by_contra! no
  rw [ae_iff] at h
  simp [no,law,Real.volume_Ioc] at h

theorem same_D (d : Cubic q) (e : Returns.Radii ρ) (inf : Diverges ρ) :
    ∃ X Y : Set ℕ, D_A X = D_A Y ∧ D_A X = Set.univ ∧ Test X 1 1 ∧ ¬Pass Y := by
  obtain ⟨α,h⟩ := law_exists (every_series d e inf 1 (by decide))
  have b : carrier Set.univ 1 := fun n => ⟨n+1,Set.mem_univ _,by omega,le_rfl⟩
  obtain ⟨β,z⟩ := law_exists (h Set.univ b)
  have t := z.base (by norm_num)
  let X := source q (Slow q ρ α) Set.univ ρ β
  have full : D_A X = Set.univ := by
    ext x
    obtain ⟨y,u,v,w⟩ := t.width x
    have xy : x=y := by omega
    exact iff_of_true (show x ∈ D_A X by rw [xy];exact u) (Set.mem_univ _)
  exact ⟨X,Set.univ,full.trans universal_D.symm,full,t,univ_fails⟩

theorem far_fails (h : Returns.Far A) : ¬ HasBoundedGaps (D_A A) := by
  rintro ⟨w,_,r⟩
  obtain ⟨d,v,l,u⟩ := r 1
  obtain ⟨N,t⟩ := h w
  obtain ⟨x,y,hx,hy,_,ny,z⟩ := (mem_iff A d).mp v N
  have := t y hy x hx ny (by omega)
  omega

theorem diagonal (d : Cubic q) (e : Returns.Radii ρ) (p : Returns.Aperiodic a) :
    ¬ HasBoundedGaps (D_A (Returns.Sample q ρ a a 0)) := by
  have sub : Returns.Sample q ρ a a 0 ⊆ ordinary Set.univ q ρ a := by
    intro x h
    rw [← zero_delay] at h
    rcases h with ⟨j,r,rfl⟩|⟨u,v,_⟩
    · refine ⟨d.mono.monotone (Nat.zero_le _),?_,Set.mem_univ _⟩
      intro i g
      obtain ⟨k,y⟩ := r.1
      exact ⟨k,y.trans_le (e.2.1 (d.mono.le_iff_le.mp g))⟩
    exact ⟨u,v,Set.mem_univ _⟩
  apply far_fails
  intro H
  obtain ⟨N,t⟩ := ordinary_far (q:=q) (B:=Set.univ) e p H
  exact ⟨N,fun x h y k => t x (sub h) y (sub k)⟩

end
end Erdos332.Flux.Law

/-! ## Borel -/

/-! The assertion about *all* edited words contains an uncountable
quantifier. For the joint null set we transfer a Borel envelope instead. -/
namespace Erdos332.Flux.Law
open MeasureTheory Set intervalIntegral Filter Topology
open scoped Classical
set_option autoImplicit false
noncomputable section

def orbit (q : ℕ → ℕ) (ρ : ℕ → ℝ) (p : ℝ × ℝ) :=
  Returns.Sample q ρ p.1 p.2 0

def Envelope (q J : ℕ → ℕ) (X : Set ℕ) (w : ℕ → ℝ) :=
  ∀ s i r : ℕ, ∀ᶠ n in atTop,
    (16-1/((r:ℝ)+1))*w n ≤ readout q X s 47 i (J n) ∧
    (readout q X s 47 i (J n):ℝ) ≤ (16*47+1/((r:ℝ)+1))*w n

variable {q J : ℕ → ℕ} {ρ w : ℕ → ℝ} {X : Set ℕ}

theorem envelope_iff (h : Fast w) :
    Envelope q J X w ↔ Balanced q J X 47 w 4 := by
  constructor
  · intro p z i l u hl hu
    push_cast at hu
    obtain ⟨r,a⟩ := exists_nat_one_div_lt
      (show 0 < min (16-l) (u-16*47) from lt_min (by linarith) (by linarith))
    obtain ⟨v,x⟩ := lt_min_iff.mp a
    filter_upwards [p z i r,h.large.eventually (eventually_ge_atTop 0)] with n k t
    exact ⟨le_trans (mul_le_mul_of_nonneg_right (by linarith) t) k.1,
      k.2.trans (mul_le_mul_of_nonneg_right (by linarith) t)⟩
  intro b z i r
  have p : 0 < (1:ℝ)/((r:ℝ)+1) := by positivity
  apply b z i
  · linarith
  · push_cast;linarith

theorem fixed_prop (P : Prop) : MeasurableSet { _p : ℝ × ℝ | P } := by
  by_cases p : P <;> simp [p]

theorem gate_event {f : ℝ × ℝ → ℝ} (v : Continuous f) (y r : ℝ) :
    MeasurableSet {p | Returns.Near (f p) y r} := by
  simp only [Returns.Near,ofPred_exists]
  exact MeasurableSet.iUnion fun k =>
    (isOpen_lt ((v.sub continuous_const).sub continuous_const).abs continuous_const).measurableSet

theorem orbit_event (q : ℕ → ℕ) (ρ : ℕ → ℝ) (x : ℕ) :
    MeasurableSet {p | x ∈ orbit q ρ p} := by
  have pilot : MeasurableSet {p : ℝ × ℝ | ∃ j, Returns.Primary q ρ p.1 j ∧
      (x=q j ∨ x=q j+0)} := by
    simp only [ofPred_exists,Returns.Primary,ofPred_and]
    exact MeasurableSet.iUnion fun j =>
      ((gate_event (continuous_fst.mul continuous_const) _ _).inter
        (gate_event (continuous_fst.mul continuous_const) _ _)).inter (fixed_prop _)
  have shifts : MeasurableSet {p : ℝ × ℝ | ∀ j, q j ≤ x →
      Returns.Near (p.2*x) 0 (ρ j)} := by
    rw [ofPred_forall]
    refine MeasurableSet.iInter fun j => ?_
    by_cases v : q j ≤ x
    · simp only [v,true_implies]
      exact gate_event (continuous_snd.mul continuous_const) _ _
    simp [v]
  exact pilot.union ((fixed_prop _).inter
    (shifts.inter (gate_event (continuous_fst.mul continuous_const) _ _)))

theorem word_event (q : ℕ → ℕ) (ρ : ℕ → ℝ) (N : ℕ) (P : Finset ℕ → Prop) :
    MeasurableSet {p | P (marks (orbit q ρ p) N)} := by
  have eq : {p | P (marks (orbit q ρ p) N)} =
      {p | ∃ S, P S ∧ ∀ x, x ∈ S ↔ x ≤ N ∧ x ∈ orbit q ρ p} := by
    ext p
    simp only [mem_ofPred_eq,← mem_marks,← Finset.ext_iff]
    simp
  rw [eq,ofPred_exists]
  refine MeasurableSet.iUnion fun S => ?_
  rw [ofPred_and,ofPred_forall]
  refine (fixed_prop _).inter (MeasurableSet.iInter fun x => ?_)
  have m := (fixed_prop (x ≤ N)).inter (orbit_event q ρ x)
  by_cases u : x ∈ S
  · simp only [u,true_iff]; exact m
  simp only [u,false_iff];exact m.compl

theorem envelope_event (q J : ℕ → ℕ) (ρ w : ℕ → ℝ) :
    MeasurableSet {p | Envelope q J (orbit q ρ p) w} := by
  unfold Envelope
  simp only [eventually_atTop,ofPred_forall,ofPred_exists]
  refine MeasurableSet.iInter fun s => MeasurableSet.iInter fun i =>
    MeasurableSet.iInter fun r => MeasurableSet.iUnion fun M =>
      MeasurableSet.iInter fun n => ?_
  by_cases e : M ≤ n
  · simp only [e,iInter_true]
    exact word_event q ρ (q (J n)-1) (fun S =>
      (16-1/((r:ℝ)+1))*w n ≤ profile S s 47 i ∧
      (profile S s 47 i:ℝ) ≤ (16*47+1/((r:ℝ)+1))*w n)
  simp [e]

end
end Erdos332.Flux.Law

/-! ## Joint -/

/-! A single exceptional set for all choices of edits after observing
both parameters. No measurability assumption on the choice is needed. -/
namespace Erdos332.Flux.Law
open MeasureTheory Set intervalIntegral Filter Topology
open scoped Classical
set_option autoImplicit false
noncomputable section

theorem band_event : MeasurableSet {p : ℝ × ℝ | Returns.Band p.1} :=
  (measurableSet_le measurable_const measurable_fst).inter
    (measurableSet_le measurable_fst measurable_const)

theorem conditional_event (q J : ℕ → ℕ) (ρ w : ℕ → ℝ) :
    MeasurableSet {p : ℝ × ℝ | Returns.Band p.1 → Envelope q J (orbit q ρ p) w} := by
  simp only [imp_iff_not_or,ofPred_or]
  exact band_event.compl.union (envelope_event q J ρ w)

variable {q J : ℕ → ℕ} {ρ : ℕ → ℝ}

theorem both_bounded (d : Cubic q) (e : Returns.Radii ρ) (r : ∀ i, ρ i ≤ 1/2)
    (inf : Diverges ρ) :
    ∀ᵐ p ∂law.prod law, Returns.Band p.1 →
      Robust q (orbit q ρ p) 47 (scale ρ) 16 := by
  obtain ⟨J,t,h⟩ := checkpoints inf
  have : IsFiniteMeasure law := ⟨by
    rw [law,Measure.restrict_apply_univ,Real.volume_Ioc]
    finiteness⟩
  have joint : ∀ᵐ p ∂law.prod law, Returns.Band p.1 →
      Envelope q J (orbit q ρ p) (fun i => scale ρ (J i)) := by
    apply (Measure.ae_prod_iff_ae_ae (conditional_event q J ρ _)).mpr
    filter_upwards [primary_law d e r h] with z P
    by_cases hz : Returns.Band z
    · filter_upwards [balance d e r h P (carrier47 hz)] with b a
      intro _
      apply (envelope_iff h).mpr
      simpa only [orbit,zero_delay] using a
    exact Eventually.of_forall fun _ f => (hz f).elim
  filter_upwards [joint,Measure.quasiMeasurePreserving_snd.ae generic] with p g ap
  intro b m hm K k z A u
  have bal := (envelope_iff h).mp (g b)
  have f := sparse (pilots_far d (Slow q ρ p.1)) (ordinary_far (B:=arc p.1) (q:=q) e ap)
  change ∀ D, ∃ B, ∀ k, Sparse (marks (source q (Slow q ρ p.1) (arc p.1) ρ p.2) k) B D at f
  simp only [zero_delay] at f
  exact bal.edited (by decide) f h hm k (by norm_num;exact z) (t.eventually u)

theorem joint (d : Cubic q) (e : Returns.Radii ρ) (inf : Diverges ρ) :
    ∀ᵐ p ∂law.prod law, Returns.Band p.1 →
      Robust q (orbit q ρ p) 47 (scale ρ) 16 := by
  obtain ⟨t,r⟩ := (e.2.2.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2))).exists
  have y : ∀ i, skip ρ t i ≤ 1/2 := fun _ => (e.2.1 (Nat.le_add_right _ _)).trans r.le
  have a : ∀ i, scale ρ (t+i)=scale ρ t + scale (skip ρ t) i := by
    intro i; simp only [scale,Finset.sum_range_add,skip]
  have z := skip_inf inf a
  filter_upwards [both_bounded (skip_clock d t) (skip_radii e t) y z] with p k
  intro b
  have v := tail_source d e t (Slow q ρ p.1) (arc p.1) p.2
  change ∀ x ≥ q t, x ∈ source (skip q t) (Slow (skip q t) (skip ρ t) p.1)
    (arc p.1) (skip ρ t) p.2 ↔ x ∈ source q (Slow q ρ p.1) (arc p.1) ρ p.2 at v
  simp only [zero_delay] at v
  exact robust_tail a z v (k b)

end
end Erdos332.Flux.Law

/-! ## Bridge -/

/-! Independent spelling of the source and edit bound as in the paper. -/
namespace Erdos332.Flux.Law
open MeasureTheory Set intervalIntegral Filter Topology
open scoped Classical
set_option autoImplicit false
noncomputable section

def data (q : ℕ → ℕ) (ρ : ℕ → ℝ) (α β : ℝ) : Set ℕ :=
  {n | (∃ j, n = q j ∧ (∃ u : ℤ, |α*n-u| < ρ j) ∧ (∃ v : ℤ, |α*(n:ℝ)^2-v| < ρ j)) ∨
    ((∃ j, q j ≤ n ∧ n < q (j+1) ∧ ∃ u : ℤ, |β*n-u| < ρ j) ∧
      ∃ v : ℤ, 7/16 < α*(n:ℝ)^2-v ∧ α*(n:ℝ)^2-v < 9/16)}

def flips (A X : Set ℕ) (N : ℕ) :=
  ((Finset.range N).filter fun n => ¬(n ∈ A ↔ n ∈ X)).card

variable {q : ℕ → ℕ} {ρ : ℕ → ℝ} {a b : ℝ}

theorem epoch (d : Cubic q) (n : ℕ) (h : q 0 ≤ n) :
    ∃ j, q j ≤ n ∧ n < q (j+1) := by
  have p : ∃ t, n < q t := ⟨n+1,lt_of_lt_of_le (Nat.lt_succ_self n) (d.mono.id_le _)⟩
  have f := Nat.find_spec p
  have nz : 0 < Nat.find p := by
    by_contra! e
    rw [show Nat.find p = 0 by omega] at f
    omega
  exact ⟨Nat.find p - 1,le_of_not_gt (Nat.find_min p (by omega : Nat.find p - 1 < Nat.find p)),
    by rwa [Nat.sub_add_cancel nz]⟩

theorem data_eq (d : Cubic q) (e : Returns.Radii ρ) (a b : ℝ) :
    data q ρ a b = Returns.Sample q ρ a b 0 := by
  ext n
  have gate : (∃ v : ℤ, 7/16 < a*(n:ℝ)^2-v ∧ a*(n:ℝ)^2-v < 9/16) ↔
      Returns.Near (a*(n:ℝ)^2) (1/2) (1/16) := by
    apply exists_congr
    intro v
    rw [abs_lt]
    constructor <;> rintro ⟨l,r⟩ <;> constructor <;> linarith
  have ord : (∃ j, q j ≤ n ∧ n < q (j+1) ∧ ∃ u : ℤ, |b*n-u| < ρ j) ↔
      q 0 ≤ n ∧ ∀ j, q j ≤ n → Returns.Near (b*n) 0 (ρ j) := by
    simp only [Returns.Near,sub_zero]
    constructor
    · rintro ⟨j,l,r,u,h⟩
      refine ⟨(d.mono.monotone (Nat.zero_le _)).trans l,fun i f => ⟨u,h.trans_le (e.2.1 ?_)⟩⟩
      exact Nat.le_of_lt_succ (d.mono.lt_iff_lt.mp (f.trans_lt r))
    rintro ⟨g,f⟩
    obtain ⟨j,l,r⟩ := epoch d n g
    exact ⟨j,l,r,f j l⟩
  simp only [data,Returns.Sample,Returns.Regular,mem_ofPred_eq,gate,ord,and_assoc,add_zero,or_self]
  apply or_congr_left
  apply exists_congr
  intro j
  simp only [Returns.Primary,Returns.Near,sub_zero]
  constructor
  · rintro ⟨rfl,p⟩
    exact ⟨p,rfl⟩
  rintro ⟨p,rfl⟩
  exact ⟨rfl,p⟩

theorem damage_eq (d : Cubic q) (A X : Set ℕ) (j : ℕ) :
    damage q X A j = flips A X (q j) := by
  unfold damage flips
  congr 1
  ext n
  have e : n < q j ↔ n ≤ q j - 1 := by have := d.min j;omega
  simp only [edits,Finset.mem_union,Finset.mem_sdiff,mem_marks,
    Finset.mem_filter,Finset.mem_range,e]
  tauto

end
end Erdos332.Flux.Law

/-! ## Answer -/

/-! A proposed answer to the main question. Acceptance is a matter of
judgment, as stated in Formal Conjectures. The predicate is sufficient. -/

namespace Erdos332
open MeasureTheory Set Filter Topology
open scoped Classical
set_option autoImplicit false
noncomputable section

def erdos_332.answer : Set ℕ → Prop := Flux.Pass

theorem erdos_332 (A : Set ℕ) : erdos_332.answer A → HasBoundedGaps (D_A A) :=
  Flux.Pass.sufficient

open Flux Flux.Law

theorem flux_application (q : ℕ → ℕ) (ρ : ℕ → ℝ)
    (lo : 2 ≤ q 0) (grow : ∀ i, (q i)^3 ≤ q (i+1))
    (p : ∀ i, 0 < ρ i) (decr : Antitone ρ) (null : Tendsto ρ atTop (𝓝 0))
    (inf : Tendsto (fun J => ∑ i ∈ Finset.range J, (ρ i)^3) atTop atTop) :
    ∀ᵐ z ∂law.prod law, 1/500 ≤ z.1 → z.1 ≤ 1/499 →
      let X := data q ρ z.1 z.2
      (Test X 47 1 ∧ ∀ u : ℤ, ∃ d ∈ D_A X, u ≤ d ∧ d < u+47) ∧
      ∀ m : ℕ, 0 < m → ∀ K : ℝ, 0 ≤ K → K < 16*m → ∀ A : Set ℕ,
        (∀ᶠ J in atTop, (flips A X (q J) : ℝ) ≤ K * ∑ i ∈ Finset.range J, (ρ i)^3) →
        Test A 47 m ∧ erdos_332.answer A ∧ HasBoundedGaps (D_A A) ∧
        ∀ u : ℤ, ∃ d ∈ D_A A, u ≤ d ∧ d < u+((m*47:ℕ):ℤ) := by
  have d : Cubic q := ⟨lo,grow⟩
  have e : Returns.Radii ρ := ⟨p,decr,null⟩
  filter_upwards [joint d e inf] with z h
  intro l r X
  have g : Robust q X 47 (scale ρ) 16 := by
    rw [show X = orbit q ρ z from data_eq d e _ _]
    exact h ⟨l,r⟩
  have t := g.base (by norm_num)
  refine ⟨⟨t,by simpa using t.width⟩,?_⟩
  intro m mp K k b A s
  have v := g m mp K k b A (by simpa only [Budget,damage_eq d,scale] using s)
  have w : erdos_332.answer A := ⟨47,m,v⟩
  exact ⟨v,w,erdos_332 A w,v.width⟩

theorem positive_rectangle :
    0 < law.prod law (Icc (1/500) (1/499) ×ˢ Ioc 0 1) := by
  have : IsFiniteMeasure law := ⟨by
    rw [law,Measure.restrict_apply_univ,Real.volume_Ioc]
    finiteness⟩
  have sub : Icc (1/500:ℝ) (1/499) ⊆ Ioc (0:ℝ) 1 :=
    fun x t => ⟨lt_of_lt_of_le (by norm_num) t.1,t.2.trans (by norm_num)⟩
  rw [Measure.prod_prod,law,Measure.restrict_apply measurableSet_Icc,
    Measure.restrict_apply measurableSet_Ioc,inter_eq_left.mpr sub,inter_self,
    Real.volume_Icc,Real.volume_Ioc]
  rw [← ENNReal.ofReal_mul (by norm_num)]
  exact ENNReal.ofReal_pos.mpr (by norm_num)

end
end Erdos332

/-! ## Levels -/

/-! Quadratic levels interpolate upper estimates to every cutoff. -/
namespace Erdos332.Flux.Law
open MeasureTheory Set intervalIntegral Filter Topology
open scoped Classical
set_option autoImplicit false
noncomputable section

def level (i : ℕ) : ℝ := ((i:ℝ)+1)*(i+2)

theorem level_pos (i : ℕ) : 0 < level i := by unfold level; positivity

theorem level_mono : Monotone level := by
  intro i j h
  unfold level
  gcongr

theorem level_inf : Tendsto level atTop atTop := by
  apply tendsto_atTop_mono _ (tendsto_natCast_atTop_atTop (R:=ℝ))
  intro i
  simp only [level]
  nlinarith [(show (0:ℝ) ≤ i by positivity)]

theorem level_sum : Summable fun i => 1 / level i := by
  let f : ℕ → ℝ := fun i => 1 / ((i:ℝ)+1)
  have w : Tendsto f atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  suffices d : HasSum (fun i => 1 / level i) (f 0 - 0) from d.summable
  apply (hasSum_iff_tendsto_nat_of_nonneg (fun _ => div_nonneg zero_le_one
    (level_pos _).le) _).mpr
  apply (tendsto_const_nhds.sub w).congr
  intro i
  rw [← Finset.sum_range_sub']
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [f,level,Nat.cast_succ,show (j:ℝ)+1+1=j+2 by ring]
  field_simp
  ring

structure Gauge (v : ℕ → ℝ) : Prop where
  start : v 0 = 0
  mono : Monotone v
  step : ∀ i, v (i+1) ≤ v i + 1
  inf : Tendsto v atTop atTop

def Grid (v : ℕ → ℝ) (J : ℕ → ℕ) :=
  ∀ i, level i ≤ v (J i) ∧ v (J i) ≤ level i + 1

variable {v : ℕ → ℝ} {J : ℕ → ℕ}

theorem Gauge.grid (g : Gauge v) :
    ∃ J, Grid v J ∧ Fast (fun i => v (J i)) := by
  have a : ∀ i, ∃ j, level i ≤ v j := fun i =>
    (g.inf.eventually (eventually_ge_atTop (level i))).exists
  let J := fun i => Nat.find (a i)
  have l : ∀ i, level i ≤ v (J i) := fun i => Nat.find_spec (a i)
  refine ⟨J,fun i => ⟨l i,?_⟩,tendsto_atTop_mono l level_inf,
    Summable.of_nonneg_of_le (fun i => div_nonneg zero_le_one ((level_pos i).le.trans (l i)))
      (fun i => one_div_le_one_div_of_le (level_pos i) (l i)) level_sum⟩
  have p : 0 < J i := by
    by_contra! h
    have := l i
    rw [show J i = 0 by omega,g.start] at this
    exact (level_pos i).not_ge this
  have h : v (J i - 1) < level i :=
    lt_of_not_ge (Nat.find_min (a i) (show J i - 1 < J i by omega))
  have s := g.step (J i - 1)
  rw [Nat.sub_add_cancel p] at s
  exact s.trans (by linarith)

end
end Erdos332.Flux.Law

/-! ## Fill -/

/-! Any monotone count with this upper rate on the grid obeys the
same asymptotic upper rate also between successive grid points. -/
namespace Erdos332.Flux.Law
open MeasureTheory Set intervalIntegral Filter Topology
open scoped Classical
set_option autoImplicit false
noncomputable section

def AtMost (f v : ℕ → ℝ) (c : ℝ) :=
  ∀ u : ℝ, c < u → ∀ᶠ n in atTop, f n ≤ u * v n

variable {v f : ℕ → ℝ} {J : ℕ → ℕ} {c : ℝ}

theorem stretch {a b : ℝ} (p : 0 ≤ a) (l : a < b) :
    ∀ᶠ n in atTop, a * (level (n+1)+1) ≤ b * level n := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop (3*a/(b-a)))] with n r
  have t := (div_le_iff₀ (sub_pos.mpr l)).mp r
  have y := mul_le_mul_of_nonneg_right t (by positivity : 0 ≤ (n:ℝ)+2)
  simp only [level,Nat.cast_succ]
  nlinarith [mul_nonneg (sub_nonneg.mpr l.le) (by positivity : 0 ≤ (n:ℝ)+2),
    mul_nonneg p (by positivity : 0 ≤ (n:ℝ)+1)]

theorem Grid.fill (j : Grid v J) (g : Gauge v) (m : Monotone f) (p : 0 ≤ c)
    (u : AtMost (fun i => f (J i)) (fun i => v (J i)) c) : AtMost f v c := by
  intro b h
  obtain ⟨a,r,s⟩ := exists_between h
  obtain ⟨M,w⟩ := eventually_atTop.mp ((u a r).and (stretch (p.trans r.le) s))
  filter_upwards [g.inf.eventually (eventually_ge_atTop (level M))] with i t
  have ex : ∃ n, v i < level n := (level_inf.eventually (eventually_gt_atTop (v i))).exists
  obtain ⟨n,k⟩ : ∃ n, Nat.find ex = n+1 := by
    have q : M < Nat.find ex := lt_of_not_ge fun r =>
      (Nat.find_spec ex).not_ge ((level_mono r).trans t)
    exact ⟨Nat.find ex-1,by omega⟩
  have low : level n ≤ v i := le_of_not_gt (Nat.find_min ex (by omega : n < Nat.find ex))
  have hi : v i < level (n+1) := k ▸ Nat.find_spec ex
  have ge : M ≤ n := by
    by_contra! h
    exact hi.not_ge ((level_mono h).trans t)
  have st : i ≤ J (n+1) := le_of_not_gt fun r =>
    hi.not_ge ((j (n+1)).1.trans (g.mono r.le))
  calc
    _ ≤ f (J (n+1)) := m st
    _ ≤ a * v (J (n+1)) := (w (n+1) (by omega)).1
    _ ≤ a * (level (n+1)+1) := mul_le_mul_of_nonneg_left (j _).2 (p.trans r.le)
    _ ≤ b * level n := (w n ge).2
    _ ≤ _ := mul_le_mul_of_nonneg_left low (p.trans h.le)

theorem scale_gauge {ρ : ℕ → ℝ} (e : Returns.Radii ρ) (r : ∀ i, ρ i ≤ 1/2)
    (inf : Diverges ρ) : Gauge (scale ρ) := by
  refine ⟨by simp [scale],monotone_nat_of_le_succ (fun i => ?_),fun i => ?_,inf⟩
  · rw [scale,scale,Finset.sum_range_succ]
    exact le_add_of_nonneg_right (pow_nonneg (e.1 _).le _)
  rw [scale,scale,Finset.sum_range_succ]
  exact add_le_add_right (pow_le_one₀ (e.1 i).le (by linarith [r i])) _

end
end Erdos332.Flux.Law

/-! ## Delete -/

/-! Delete the larger endpoint of every pair at a prescribed positive
distance. Use right endpoints so prefix counts have no spill across a cutoff. -/
namespace Erdos332.Flux.Law
open MeasureTheory Set intervalIntegral Filter Topology
open scoped Classical
set_option autoImplicit false
noncomputable section

def targets (X : Set ℕ) (s : ℕ) :=
  {y : ℕ | y ∈ X ∧ ∃ x ∈ X, y = x+(s+1)}

def tally (q : ℕ → ℕ) (X : Set ℕ) (s n : ℕ) : ℝ :=
  (marks (targets X s) (q n-1)).card

def cut (X : Set ℕ) (F : Finset ℕ) :=
  X \ ⋃ s ∈ F, targets X s

variable {X A : Set ℕ} {N s b : ℕ} {F : Finset ℕ}
variable {q J : ℕ → ℕ} {P : ℕ → Prop} {B : Set ℕ} {ρ v : ℕ → ℝ} {β c : ℝ}

theorem cut_sub (X : Set ℕ) (F : Finset ℕ) : cut X F ⊆ X := sdiff_subset

theorem cut_misses (X : Set ℕ) (h : s ∈ F) :
    ((s:ℤ)+1) ∉ D_A (cut X F) := by
  intro u
  obtain ⟨y,x,hy,hx,_,_,e⟩ := (mem_iff _ _).mp u 0
  exact hy.2 (mem_iUnion.mpr ⟨s,mem_iUnion.mpr ⟨h,hy.1,x,hx.1,by omega⟩⟩)

theorem cut_cost (q : ℕ → ℕ) (X : Set ℕ) (F : Finset ℕ) (n : ℕ) :
    (damage q X (cut X F) n:ℝ) ≤ ∑ s ∈ F, tally q X s n := by
  let R := q n-1
  have sub : edits (marks X R) (marks (cut X F) R) ⊆
      F.biUnion (fun s => marks (targets X s) R) := by
    intro x h
    simp only [edits,Finset.mem_union,Finset.mem_sdiff,mem_marks] at h
    rcases h with ⟨⟨a,b⟩,k⟩|⟨⟨a,b⟩,k⟩
    · have f : x ∈ ⋃ s ∈ F, targets X s := by
        by_contra no
        exact k ⟨a,b,no⟩
      obtain ⟨s,r⟩ := mem_iUnion.mp f
      obtain ⟨p,t⟩ := mem_iUnion.mp r
      exact Finset.mem_biUnion.mpr ⟨s,p,mem_marks.mpr ⟨a,t⟩⟩
    exact (k ⟨a,b.1⟩).elim
  unfold tally damage
  exact_mod_cast (Finset.card_le_card sub).trans Finset.card_biUnion_le

theorem target_bound (h : Sparse (marks X N) b (s+1)) :
    (marks (targets X s) N).card ≤ b + profile (marks X N) s 1 0 := by
  rw [count]
  have sub : marks (targets X s) N ⊆
      (Finset.range b ∪ losses (marks X N) s 1 0).image (fun x => x+(s+1)) := by
    intro y t
    obtain ⟨u,v,x,k,rfl⟩ := mem_marks.mp t
    refine Finset.mem_image.mpr ⟨x,Finset.mem_union.mpr ?_,rfl⟩
    by_cases w : x < b
    · exact Or.inl (Finset.mem_range.mpr w)
    have px := mem_marks.mpr (show x ≤ N ∧ x ∈ X from ⟨by omega,k⟩)
    have py := mem_marks.mpr ⟨u,v⟩
    right
    apply Finset.mem_sdiff.mpr
    constructor
    · refine in_ends.mpr ⟨px,fun z hz r => ?_⟩
      by_contra! p
      exact h x px z hz _ py (by omega) r (by omega) le_rfl
    intro m
    have := (in_ends.mp m).2 _ py (by omega)
    omega
  apply ((Finset.card_le_card sub).trans Finset.card_image_le).trans
  exact (Finset.card_union_le _ _).trans (by rw [Finset.card_range])

theorem tally_mono (d : Cubic q) (X : Set ℕ) (s : ℕ) :
    Monotone (tally q X s) := by
  intro i j h
  apply Nat.cast_le.mpr
  apply Finset.card_le_card
  intro x r
  exact mem_marks.mpr ⟨(mem_marks.mp r).1.trans (Nat.sub_le_sub_right (d.mono.monotone h) 1),
    (mem_marks.mp r).2⟩

end
end Erdos332.Flux.Law

/-! ## Cost -/

/-! No carrier assumption is needed to erase. -/
namespace Erdos332.Flux.Law
open MeasureTheory Set intervalIntegral Filter Topology
open scoped Classical
set_option autoImplicit false
noncomputable section

variable {q J : ℕ → ℕ} {P : ℕ → Prop} {B : Set ℕ} {ρ v : ℕ → ℝ} {β c : ℝ}

theorem finite_tally (d : Cubic q) (e : Returns.Radii ρ) (ap : Returns.Aperiodic β)
    (P : ℕ → Prop) (B : Set ℕ) (s : ℕ) :
    ∃ C : ℕ, ∀ n : ℕ,
    tally q (source q P B ρ β) s n ≤ (C:ℝ) +
      ((∑ k ∈ Finset.range 1, ((hits P (prev ρ) (forward q (s+k+1)) β n).card +
                           (hits P (prev ρ) (reverse q (s+k+1)) β n).card) : ℕ) : ℝ) := by
  obtain ⟨b,h,u⟩ := solitary (pilots_far d P) (ordinary_far (q:=q) (B:=B) e ap) (2*(s+1))
  obtain ⟨c,m⟩ := sparse (pilots_far d P) (ordinary_far (q:=q) (B:=B) e ap) (s+1)
  let N := b+2*(s+1)+1
  have x : Alone (pilots q P) N (2*(s+(0+1)*1)) :=
    fun l w y z r => h l w y z (by dsimp [N] at r;omega)
  have y : Alone (ordinary B q ρ β) N (2*(s+(0+1)*1)) :=
    fun l w y z r => u l w y z (by dsimp [N] at r;omega)
  refine ⟨c+N,fun n => ?_⟩
  have p := target_bound (m (q n-1))
  have a := upper_links (s:=s) (i:=0) (L:=1) x y (q n-1)
  rw [zero_mul,add_zero] at a
  have f := upper_links_count (s:=s) (L:=1) (N:=N) d
    (by dsimp [N];omega) P B ρ β n
  unfold tally source
  exact_mod_cast p.trans (by
    rw [add_assoc]
    exact Nat.add_le_add_left (a.trans (Nat.add_le_add_left f N)) c)

theorem tally_upper (d : Cubic q) (e : Returns.Radii ρ) (r : ∀ i, ρ i ≤ 1/2)
    (j : Grid v J) (g : Gauge v) (h : Fast (fun n => v (J n)))
    (p : 0 ≤ c) (a : Rate P ρ J (fun n => v (J n)) c) (B : Set ℕ) :
    ∀ᵐ β ∂law, ∀ s, AtMost (tally q (source q P B ρ β) s) v (4*c) := by
  filter_upwards [generic,fit_law d e r h a] with y ap k
  intro s
  apply j.fill g (tally_mono d _ s) (by positivity)
  intro z l
  obtain ⟨C,E⟩ := finite_tally d e ap P B s
  have t := (h.large.const_div_atTop (C:ℝ)).add (upper_total k s 1)
  rw [zero_add,Nat.cast_one,mul_one] at t
  filter_upwards [t.eventually_lt_const l,h.large.eventually (eventually_gt_atTop 0)]
    with i u w
  rw [← add_div,div_lt_iff₀ w] at u
  exact (E (J i)).trans u.le

end
end Erdos332.Flux.Law

/-! ## Allowance -/

/-! The limsup convention includes the sharp lower example at the
endpoint. It is expressed without real division by a possible zero. -/
namespace Erdos332.Flux.Law
open MeasureTheory Set intervalIntegral Filter Topology
open scoped Classical
set_option autoImplicit false
noncomputable section

def Allow (q : ℕ → ℕ) (X A : Set ℕ) (v : ℕ → ℝ) (K : ℝ) :=
  ∀ R : ℝ, K < R → Budget q X A v R

def CanRemove (q : ℕ → ℕ) (X : Set ℕ) (v : ℕ → ℝ) (c : ℝ) :=
  ∀ F : Finset ℕ, ∃ A ⊆ X, Allow q X A v (c * F.card) ∧
    ∀ s ∈ F, ((s:ℤ)+1) ∉ D_A A

variable {q J : ℕ → ℕ} {P : ℕ → Prop} {B X A : Set ℕ} {ρ v : ℕ → ℝ} {β c K : ℝ}
variable {L m : ℕ}

theorem Robust.allowed (r : Robust q X L v c) (hm : 0 < m)
    (l : 0 ≤ K) (h : K < c*m) (u : Allow q X A v K) : Test A L m := by
  obtain ⟨R,a,b⟩ := exists_between h
  exact r m hm R (l.trans a.le) b A (u R a)

theorem erase_all (h : ∀ s, AtMost (tally q X s) v c) (d : Tendsto v atTop atTop) :
    CanRemove q X v c := by
  intro F
  refine ⟨cut X F,cut_sub X F,?_,fun _ a => cut_misses X a⟩
  intro R p
  let δ := (R-c*F.card)/((F.card:ℝ)+1)
  have f : 0 < δ := div_pos (sub_pos.mpr p) (by positivity)
  have all := (eventually_all_finite F.finite_toSet).mpr
    (fun s _ => h s (c+δ) (lt_add_of_pos_right _ f))
  filter_upwards [all,d.eventually (eventually_ge_atTop 0)] with n a r
  apply (cut_cost _ _ _ n).trans
  refine (Finset.sum_le_sum (s:=F) (fun s k => a s k)).trans ?_
  rw [Finset.sum_const,nsmul_eq_mul,← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ r
  have t := (div_mul_cancel₀ (R-c*F.card) (show (F.card:ℝ)+1 ≠ 0 by positivity))
  change δ * ((F.card:ℝ)+1) = _ at t
  linarith

theorem CanRemove.shift {t z : ℕ} {w : ℕ → ℝ} {C : ℝ} {Y : Set ℕ}
    (a : ∀ i, v (t+i)=C+w i) (h : Tendsto w atTop atTop)
    (s : ∀ x ≥ z, x ∈ X ↔ x ∈ Y) (g : CanRemove (skip q t) X w c) :
    CanRemove q Y v c := by
  intro F
  obtain ⟨A,_,u,o⟩ := g F
  refine ⟨A ∩ Y,inter_subset_right,?_,?_⟩
  · intro R p
    obtain ⟨r,l,k⟩ := exists_between p
    obtain ⟨M,m⟩ := eventually_atTop.mp ((u r l).and
      (h.eventually (eventually_gt_atTop (((z:ℝ)-R*C)/(R-r)))))
    apply eventually_atTop.mpr
    refine ⟨t+M,fun j x => ?_⟩
    obtain ⟨i,rfl⟩ : ∃ i, j=t+i := ⟨j-t,by omega⟩
    obtain ⟨nm,b⟩ := m i (by omega)
    have sub : edits (marks Y (q (t+i)-1)) (marks (A ∩ Y) (q (t+i)-1)) ⊆
        edits (marks Y (q (t+i)-1)) (marks A (q (t+i)-1)) := by
      intro n p
      simp only [edits,Finset.mem_union,Finset.mem_sdiff,mem_marks,mem_inter_iff] at p ⊢
      tauto
    have le : damage q Y (A ∩ Y) (t+i) ≤ damage (skip q t) X A i + z :=
      (Finset.card_le_card sub).trans (damage_tail (fun y r => (s y r).symm) A _)
    have e : (damage q Y (A ∩ Y) (t+i):ℝ) ≤ damage (skip q t) X A i + (z:ℝ) :=
      by exact_mod_cast le
    rw [a]
    linarith [(div_lt_iff₀ (sub_pos.mpr k)).mp b]
  intro s m d
  apply o s m
  rw [mem_iff] at d ⊢
  intro N
  obtain ⟨x,y,hx,hy,k⟩ := d N
  exact ⟨x,y,hx.1,hy.1,k⟩

end
end Erdos332.Flux.Law

/-! ## Blind -/

/-! No common positive return, even after the clock, radii, pilot
angle, ordinary angle and carrier have all been fixed. -/
namespace Erdos332.Flux.Law
open MeasureTheory Set intervalIntegral Filter Topology
open scoped Classical
set_option autoImplicit false
noncomputable section

variable {q J : ℕ → ℕ} {P : ℕ → Prop} {B X A : Set ℕ} {ρ v : ℕ → ℝ} {β c K : ℝ}
variable {L m : ℕ}

theorem erase_cube (d : Cubic q) (e : Returns.Radii ρ) (r : ∀ i, ρ i ≤ 1/2)
    (inf : Diverges ρ) :
    ∀ᵐ α ∂law, ∀ B : Set ℕ,
      ∀ᵐ β ∂law, CanRemove q (source q (Slow q ρ α) B ρ β) (scale ρ) 16 := by
  have g := scale_gauge e r inf
  obtain ⟨J,j,h⟩ := g.grid
  filter_upwards [primary_law d e r h] with z p
  intro S
  filter_upwards [tally_upper d e r j g h (by norm_num : (0:ℝ) ≤ 4) p S] with b u
  simpa only [show (4:ℝ)*4=16 by norm_num] using erase_all u inf

theorem erase_series (d : Cubic q) (e : Returns.Radii ρ) (inf : Diverges ρ) :
    ∀ᵐ α ∂law, ∀ B : Set ℕ,
      ∀ᵐ β ∂law, CanRemove q (source q (Slow q ρ α) B ρ β) (scale ρ) 16 := by
  obtain ⟨t,r⟩ := (e.2.2.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2))).exists
  have y : ∀ i, skip ρ t i ≤ 1/2 := fun _ => (e.2.1 (Nat.le_add_right _ _)).trans r.le
  have a : ∀ i, scale ρ (t+i)=scale ρ t + scale (skip ρ t) i := by
    intro i; simp only [scale,Finset.sum_range_add,skip]
  have z := skip_inf inf a
  filter_upwards [erase_cube (skip_clock d t) (skip_radii e t) y z] with α k
  intro S
  filter_upwards [k S] with β g
  exact CanRemove.shift a z (tail_source d e t (Slow q ρ α) S β) g

theorem CanRemove.no_common (r : Robust q X L v c)
    (z : CanRemove q X v c) (p : 0 < c) (u : ℕ) (k : 0 < u) :
    ∃ A ⊆ X, Allow q X A v c ∧ Test A L 2 ∧ HasBoundedGaps (D_A A) ∧ (u:ℤ) ∉ D_A A := by
  obtain ⟨A,t,h,w⟩ := z {u-1}
  rw [Finset.card_singleton,Nat.cast_one,mul_one] at h
  have v := r.allowed (by decide : 0 < 2) p.le (by norm_num;linarith) h
  have o := w (u-1) (by simp)
  rw [show ((u-1:ℕ):ℤ)+1=(u:ℤ) by omega] at o
  exact ⟨A,t,h,v,Pass.sufficient ⟨L,2,v⟩,o⟩

theorem blind (d : Cubic q) (e : Returns.Radii ρ) (inf : Diverges ρ) :
    ∀ᵐ α ∂law, Returns.Band α → ∀ᵐ β ∂law,
      let X := data q ρ α β
      Robust q X 47 (scale ρ) 16 ∧ CanRemove q X (scale ρ) 16 ∧
      ∀ u : ℕ, 0 < u → ∃ A ⊆ X, Allow q X A (scale ρ) 16 ∧
        Test A 47 2 ∧ HasBoundedGaps (D_A A) ∧ (u:ℤ) ∉ D_A A := by
  filter_upwards [undelayed d e inf,erase_series d e inf] with a t y
  intro ha
  filter_upwards [t ha,y (arc a)] with b g k
  rw [zero_delay] at k
  simp only [data_eq d e]
  exact ⟨g,k,k.no_common g (by norm_num)⟩

end
end Erdos332.Flux.Law

/-! ## Sharp -/

/-! Best possible width from the carrier bound and the edit budget
alone. This sharpness claim concerns the full class of carriers. -/
namespace Erdos332.Flux.Law
open MeasureTheory Set intervalIntegral Filter Topology
open scoped Classical
set_option autoImplicit false
noncomputable section

def multiples (L : ℕ) := {n : ℕ | L ∣ n}

def Hole (A : Set ℕ) (w : ℕ) :=
  ∀ d ∈ D_A A, 0 < d → (w:ℤ) ≤ d

variable {q : ℕ → ℕ} {P : ℕ → Prop} {X A : Set ℕ} {ρ v : ℕ → ℝ} {β c K : ℝ}
variable {L m : ℕ}

theorem multiple_carrier (h : 0 < L) : carrier (multiples L) L := by
  intro n
  exact ⟨L*(n/L+1),dvd_mul_right _ _,Nat.lt_mul_div_succ n h,by
    rw [Nat.mul_add,Nat.mul_one]
    exact Nat.add_le_add_right (Nat.mul_div_le _ _) L⟩

theorem multiple_source (h : ∀ i, L ∣ q i) :
    source q P (multiples L) ρ β ⊆ multiples L := by
  rintro x (⟨i,_,rfl⟩|⟨_,_,p⟩)
  · exact h _
  exact p

theorem puncture (h : A ⊆ multiples L) (n : ℕ)
    (avoid : ∀ i < n, ((L*(i+1)-1:ℕ):ℤ)+1 ∉ D_A A) : Hole A ((n+1)*L) := by
  intro d hd p
  obtain ⟨x,y,u,t,_,_,e⟩ := (mem_iff _ _).mp hd 0
  obtain ⟨i,r⟩ := Nat.dvd_sub (show L ∣ x from h u) (show L ∣ y from h t)
  by_contra! a
  rw [Nat.mul_comm] at a
  have b := Nat.lt_of_mul_lt_mul_left (show L*i < L*(n+1) by omega)
  cases i with
  | zero => simp at r; omega
  | succ k =>
    have f := avoid k (by omega)
    rw [show ((L*(k+1)-1:ℕ):ℤ)+1 = d by omega] at f
    exact f hd

theorem CanRemove.hole (h : CanRemove q X v c) (l : X ⊆ multiples L)
    (p : 0 ≤ c) (n : ℕ) (b : c*n ≤ K) :
    ∃ A ⊆ X, Allow q X A v K ∧ Hole A ((n+1)*L) := by
  let F := (Finset.range n).image (fun i => L*(i+1)-1)
  have f : F.card ≤ n := Finset.card_image_le.trans (by simp)
  obtain ⟨A,t,g,u⟩ := h F
  have v := (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr f) p).trans b
  refine ⟨A,t,fun R r => g R (v.trans_lt r),puncture (t.trans l) n ?_⟩
  intro i hi
  exact u _ (Finset.mem_image.mpr ⟨i,Finset.mem_range.mpr hi,rfl⟩)

def Width (A : Set ℕ) (w : ℕ) :=
  ∀ u : ℤ, ∃ d ∈ D_A A, u ≤ d ∧ d < u+(w:ℤ)

def Best (q : ℕ → ℕ) (X : Set ℕ) (L : ℕ) (v : ℕ → ℝ) (K : ℝ) (m : ℕ) :=
  (∀ A : Set ℕ, Allow q X A v K → Test A L m ∧ Width A (m*L)) ∧
  ∃ A ⊆ X, Allow q X A v K ∧ ∀ w < m*L, ¬Width A w

theorem best (h : Robust q X L v c) (g : CanRemove q X v c)
    (l : X ⊆ multiples L) (p : 0 < c) (k : 0 ≤ K) :
    Best q X L v K (⌊K/c⌋₊+1) := by
  let n := ⌊K/c⌋₊
  have low : c*n ≤ K := (le_div_iff₀' p).mp (Nat.floor_le (div_nonneg k p.le))
  have hi : K < c*((n+1:ℕ):ℝ) := by
    rw [Nat.cast_add,Nat.cast_one]
    exact (div_lt_iff₀' p).mp (Nat.lt_floor_add_one (K/c))
  obtain ⟨A,t,u,o⟩ := g.hole l p.le n low
  refine ⟨fun Y y => ?_,A,t,u,?_⟩
  · have a := h.allowed (Nat.succ_pos n) k hi y
    exact ⟨a,a.width⟩
  intro w r y
  obtain ⟨z,f,a,b⟩ := y 1
  change w < (n+1)*L at r
  have := o z f (by omega)
  omega

theorem optimal_series (d : Cubic q) (e : Returns.Radii ρ) (inf : Diverges ρ)
    (l : 0 < L) (m : ∀ i, L ∣ q i) :
    ∀ᵐ α ∂law, ∀ᵐ β ∂law, ∀ K : ℝ, 0 ≤ K →
      Best q (source q (Slow q ρ α) (multiples L) ρ β) L (scale ρ) K (⌊K/16⌋₊+1) := by
  filter_upwards [every_series d e inf L l,erase_series d e inf] with a p u
  filter_upwards [p _ (multiple_carrier l),u (multiples L)] with b g t
  exact fun _ k => best g t (multiple_source m) (by norm_num) k

end
end Erdos332.Flux.Law

/-! ## Thin -/

/-! Any recurring difference set can be realized by a subword that can
be deleted completely at asymptotically zero cost, for any divergent gauge. -/
namespace Erdos332.Flux.Law
open MeasureTheory Set intervalIntegral Filter Topology
open scoped Classical
set_option autoImplicit false
noncomputable section

theorem small_batch (X : Set ℕ) (d : ℤ) (M N : ℕ) :
    ∃ S : Finset ℕ, S.card ≤ 2 ∧ (∀ x ∈ S, x ∈ X ∧ M ≤ x) ∧
      (d ∈ D_A X → ∃ x ∈ S, ∃ y ∈ S, N ≤ x ∧ N ≤ y ∧ (x:ℤ)-y=d) := by
  by_cases h : d ∈ D_A X
  · obtain ⟨x,y,hx,hy,b,c,e⟩ := (mem_iff _ _).mp h (N+M)
    refine ⟨{x,y},by exact (Finset.card_insert_le _ _).trans (by simp),?_,fun _ =>
      ⟨x,by simp,y,by simp,by omega,by omega,e⟩⟩
    simp only [Finset.mem_insert,Finset.mem_singleton]
    rintro a (rfl|rfl)
    · exact ⟨hx,by omega⟩
    exact ⟨hy,by omega⟩
  exact ⟨∅,by simp,by simp,fun m => (h m).elim⟩

theorem batch_cover (X : Set ℕ) (T : ℕ → ℕ) :
    ∃ Y ⊆ X, D_A Y = D_A X ∧ ∃ f : ℕ → Finset ℕ,
      (∀ i, (f i).card ≤ 2) ∧ ∀ x ∈ Y, ∃ i, T i ≤ x ∧ x ∈ f i := by
  let code := Denumerable.ofNat (ℤ × ℕ)
  choose f w h u using fun i => small_batch X (code i).1 (T i) (code i).2
  let Y : Set ℕ := {x | ∃ i, x ∈ f i}
  have sub : Y ⊆ X := by
    rintro x ⟨i,p⟩
    exact (h i x p).1
  refine ⟨Y,sub,?_,f,w,?_⟩
  · ext d
    rw [mem_iff,mem_iff]
    constructor
    · intro a n
      obtain ⟨x,y,x1,y1,v⟩ := a n
      exact ⟨x,y,sub x1,sub y1,v⟩
    intro a n
    let i := Encodable.encode (d,n)
    have r := u i
    rw [show code i = (d,n) from Denumerable.ofNat_encode _] at r
    obtain ⟨x,hx,y,hy,m⟩ := r ((mem_iff X d).mpr a)
    exact ⟨x,y,⟨i,hx⟩,⟨i,hy⟩,m⟩
  rintro x ⟨i,p⟩
  exact ⟨i,(h i x p).2,p⟩

theorem budget_root {v R : ℝ} (p : 0 < R) (h : 4/R^2 ≤ v)
    {i : ℕ} (a : ((i:ℝ)+1)^2 ≤ v) : i < ⌊R*v/2⌋₊ := by
  apply Nat.le_floor
  rw [Nat.cast_succ,le_div_iff₀ (by norm_num : (0:ℝ) < 2)]
  have l := (div_le_iff₀ (by positivity : 0 < R^2)).mp h
  have b : 0 ≤ v := le_trans (sq_nonneg _) a
  have u := mul_le_mul_of_nonneg_right l b
  nlinarith [mul_nonneg p.le b]

end
end Erdos332.Flux.Law

/-! ## Contrast -/

/-! The same D, within the same nominal tape, with radically different
guarantees against deletion. -/
namespace Erdos332.Flux.Law
open MeasureTheory Set intervalIntegral Filter Topology
open scoped Classical
set_option autoImplicit false
noncomputable section

variable {q : ℕ → ℕ} {X A : Set ℕ} {ρ v : ℕ → ℝ} {K : ℝ} {L : ℕ}

theorem thinning (d : Cubic q) (g : Tendsto v atTop atTop) (X : Set ℕ) :
    ∃ Y ⊆ X, D_A Y = D_A X ∧ Allow q Y ∅ v 0 := by
  choose t u using fun i : ℕ => eventually_atTop.mp (g.eventually
    (eventually_ge_atTop (((i:ℝ)+1)^2)))
  obtain ⟨Y,y,s,f,w,h⟩ := batch_cover X (fun i => q (t i))
  refine ⟨Y,y,s,?_⟩
  intro R p
  filter_upwards [g.eventually (eventually_ge_atTop (4/R^2))] with j a
  let M := ⌊R*v j/2⌋₊
  have b : marks Y (q j-1) ⊆ (Finset.range M).biUnion f := by
    intro x h'
    obtain ⟨m,n⟩ := mem_marks.mp h'
    obtain ⟨i,r,k⟩ := h x n
    have e : t i < j := d.mono.lt_iff_lt.mp (by have := d.min j; omega)
    exact Finset.mem_biUnion.mpr ⟨i,Finset.mem_range.mpr (budget_root p a (u i j e.le)),k⟩
  have l : (marks Y (q j-1)).card ≤ M*2 :=
    ((Finset.card_le_card b).trans Finset.card_biUnion_le).trans
      ((Finset.sum_le_sum (fun i _ => w i)).trans (by simp))
  have o : 0 ≤ R*v j/2 := by have : 0 ≤ v j := le_trans (by positivity) a;positivity
  have r : ((marks Y (q j-1)).card : ℝ) ≤ (M:ℝ)*2 := by exact_mod_cast l
  have e : (M:ℝ) ≤ R*v j/2 := Nat.floor_le o
  simp only [damage,edits,show marks ∅ (q j-1) = ∅ by simp [marks],
    Finset.sdiff_empty,Finset.empty_sdiff,Finset.union_empty]
  linarith

def Stable (q : ℕ → ℕ) (X : Set ℕ) (v : ℕ → ℝ) :=
  ∀ A ⊆ X, Allow q X A v 0 → HasBoundedGaps (D_A A)

theorem contrast (d : Cubic q) (g : Tendsto v atTop atTop) (r : Robust q X L v K)
    (p : 0 < K) :
    Stable q X v ∧ ∃ Y ⊆ X, D_A Y = D_A X ∧ ¬ Stable q Y v := by
  obtain ⟨Y,y,t,u⟩ := thinning d g X
  refine ⟨fun A _ e => Pass.sufficient ⟨L,1,r.allowed (by decide)
    le_rfl (by simpa) e⟩,Y,y,t,?_⟩
  intro h
  exact far_fails (A:=∅) (by intro D;exact ⟨0,by simp⟩) (h ∅ (empty_subset _) u)

end
end Erdos332.Flux.Law

/-! ## Plan -/

/-! A schedule consists of one prescribed prefix and one prescribed
cap at each level. No unbounded search on the input word remains. -/
namespace Erdos332.Flux.Law
open MeasureTheory Set intervalIntegral Filter Topology
open scoped Classical
set_option autoImplicit false
noncomputable section

def Scheduled (N b : ℕ → ℕ) (A : Set ℕ) (L m : ℕ) :=
  0 < L ∧ 0 < m ∧ ∀ᶠ k in atTop, ∀ s < L,
    Stage (marks A (N k)) L m s k (k+m) (b k)

def Answer (N b : ℕ → ℕ) (A : Set ℕ) :=
  ∃ L m, Scheduled N b A L m

theorem Scheduled.test {N b : ℕ → ℕ} {A : Set ℕ} {L m : ℕ}
    (h : Scheduled N b A L m) : Test A L m := by
  refine ⟨h.1,h.2.1,fun s l k => ?_⟩
  obtain ⟨i,r,t⟩ := ((eventually_ge_atTop k).and h.2.2).exists
  obtain ⟨_,u,v⟩ := t s l
  refine ⟨N i,i+m,b i,by omega,u,?_⟩
  unfold Dispersed at v ⊢
  exact lt_of_le_of_lt (Nat.add_le_add_left
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 r))) _) v

theorem Answer.sufficient (N b : ℕ → ℕ) (A : Set ℕ) :
    Answer N b A → HasBoundedGaps (D_A A) := by
  rintro ⟨L,m,p⟩
  exact erdos_332 A ⟨L,m,p.test⟩

theorem late {Z : Type} [MeasurableSpace Z] {μ : Measure Z} [IsFiniteMeasure μ]
    {F : ℕ → Set Z} (m : ∀ i, MeasurableSet (F i))
    (h : ∀ᵐ z ∂μ, ∀ᶠ i in atTop, z ∉ F i) :
    Tendsto (fun n => μ (F n)) atTop (𝓝 0) := by
  let G (i : ℕ) := ⋃ j ≥ i, F j
  have a : Antitone G := by
    intro i j r x y
    obtain ⟨n,t⟩ := mem_iUnion.mp y
    obtain ⟨v,u⟩ := mem_iUnion.mp t
    exact mem_iUnion.mpr ⟨n,mem_iUnion.mpr ⟨r.trans v,u⟩⟩
  have g : ∀ i, NullMeasurableSet (G i) μ := fun _ =>
    (MeasurableSet.iUnion fun j => MeasurableSet.iUnion fun _ => m j).nullMeasurableSet
  have e : μ (⋂ i, G i) = 0 := by
    apply measure_mono_null _ (ae_iff.mp h)
    intro x hx l
    obtain ⟨i,s⟩ := eventually_atTop.mp l
    obtain ⟨j,t⟩ := mem_iUnion.mp (mem_iInter.mp hx i)
    obtain ⟨r,u⟩ := mem_iUnion.mp t
    exact s j r u
  have t := tendsto_measure_iInter_atTop g a ⟨0,measure_ne_top μ _⟩
  rw [e] at t
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds t
    (fun _ => bot_le) (fun n => measure_mono (fun x hx =>
      mem_iUnion.mpr ⟨n,mem_iUnion.mpr ⟨le_rfl,hx⟩⟩))

end
end Erdos332.Flux.Law

/-! ## Screen -/

/-! A finite screen on a source prefix. The bounds in it are independent
of both the edited word and the two moments tested on that word. -/
namespace Erdos332.Flux.Law
open MeasureTheory Set intervalIntegral Filter Topology
open scoped Classical
set_option autoImplicit false
noncomputable section

def err (k : ℕ) : ℝ := 1/((k:ℝ)+1)
def lower (k : ℕ) : ℝ := 16 - err k
def upper (k : ℕ) : ℝ := 16*47 + err k
def quota (k m : ℕ) : ℝ := m*lower k - 25*err k
def lid (k : ℕ) (v : ℝ) : ℕ := ⌊lower k*v⌋₊

def Screen (k : ℕ) (v : ℝ) (S : Finset ℕ) :=
  ∀ m ∈ Finset.Icc 1 (k+1), ∀ s ∈ Finset.range 47,
    ∃ B, Sparse S B (2*(s+(k+m)*47)) ∧
    (∀ i < k+m, lid k v ≤ profile S s 47 i) ∧
    (∀ a : ℕ, (a:ℝ) ≤ quota k m * v →
      (∀ i < k+m, profile S s 47 i + 2*a ≤ (47+2*m)*lid k v) ∧
      B+a+2*k*m < m*lid k v)

theorem Screen.stage {k m s : ℕ} {S T : Finset ℕ} {v : ℝ}
    (p : Screen k v S) (h : 0 < m) (b : m ≤ k+1) (l : s < 47)
    (e : ((edits S T).card:ℝ) ≤ quota k m * v) :
    Stage T 47 m s k (k+m) (lid k v) := by
  obtain ⟨B,r,x,y⟩ := p m (Finset.mem_Icc.mpr ⟨h,b⟩) s (Finset.mem_range.mpr l)
  exact transfer le_rfl r x (y _ e).1 (y _ e).2

theorem err_pos (k : ℕ) : 0 < err k := by unfold err;positivity
theorem lower_pos (k : ℕ) : 0 < lower k := by
  have t : err k ≤ 1 := (div_le_iff₀ (by positivity : 0 < (k:ℝ)+1)).mpr (by simp)
  unfold lower
  linarith

theorem quota_inf (m : ℕ) : Tendsto (fun k => quota k m) atTop (𝓝 (16*m)) := by
  have e : Tendsto err atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  unfold quota lower
  simpa [mul_comm] using (((tendsto_const_nhds (x:=(16:ℝ))).sub e).const_mul
    (m:ℝ)).sub (e.const_mul 25)

variable {q J : ℕ → ℕ} {w : ℕ → ℝ} {X : Set ℕ}

theorem standard_screen (k : ℕ) (h : Fast w)
    (b : Balanced q J X 47 w 4)
    (a : ∀ D, ∃ B, ∀ n, Sparse (marks X n) B D) :
    ∀ᶠ n in atTop, Screen k (w n) (marks X (q (J n)-1)) := by
  apply (eventually_all_finite (Finset.Icc 1 (k+1)).finite_toSet).mpr
  intro m _
  apply (eventually_all_finite (Finset.range 47).finite_toSet).mpr
  intro s _
  obtain ⟨B,hB⟩ := a (2*(s+(k+m)*47))
  have p := err_pos k
  have l : lower k < 4*4 := by unfold lower;linarith
  have u : 4*4*(47:ℝ) < upper k := by unfold upper;linarith
  have f : quota k m < (m:ℝ)*lower k := by unfold quota;linarith
  have r : upper k + 2*quota k m < (47+2*(m:ℝ))*lower k := by
    unfold upper quota lower
    linarith
  have all : ∀ᶠ n in atTop, ∀ i ∈ Finset.range (k+m),
      lower k*w n ≤ (readout q X s 47 i (J n):ℝ) ∧
      (readout q X s 47 i (J n):ℝ) ≤ upper k*w n :=
    (eventually_all_finite (Finset.range (k+m)).finite_toSet).mpr
      fun i _ => b s i _ _ l (by push_cast;exact u)
  have x := h.large.eventually (eventually_gt_atTop
    (((B:ℝ)+2*k*m+m)/(m*lower k-quota k m)))
  have y := h.large.eventually (eventually_gt_atTop
    ((47+2*(m:ℝ))/((47+2*(m:ℝ))*lower k-(upper k+2*quota k m))))
  filter_upwards [h.large.eventually (eventually_gt_atTop 0),all,x,y] with n nd hs an bn
  refine ⟨B,hB _,fun i hi => ?_,?_⟩
  · have g := (Nat.floor_le (mul_pos (lower_pos k) nd).le).trans (hs _ (Finset.mem_range.mpr hi)).1
    exact_mod_cast g
  intro j hj
  let S := marks X (q (J n)-1)
  have set_a : ∃ T : Finset ℕ, (edits S T).card = j := by
    let T := Finset.Ico (q (J n)+1) (q (J n)+1+j)
    have dis : Disjoint T S := Finset.disjoint_left.mpr fun x v u => by
      have := (Finset.mem_Ico.mp v).1
      have := (mem_marks.mp u).1
      omega
    refine ⟨S ∪ T,?_⟩
    simp [edits,Finset.sdiff_eq_self_of_disjoint dis,T]
  obtain ⟨T,eq⟩ := set_a
  rw [← eq] at hj ⊢
  have y := floor_budget (k:=k) (s:=s) (L:=47) S T B nd (lower_pos k) hj an f
    (by push_cast;exact bn) (by push_cast;exact r) (fun i a => hs _ (Finset.mem_range.mpr a))
  exact y.2

end
end Erdos332.Flux.Law

/-! ## Calendar -/

/-! A deterministic choice for each fixed source law. The analytical
statement is uniform over all words within the error allowance. -/
namespace Erdos332.Flux.Law
open MeasureTheory Set intervalIntegral Filter Topology
open scoped Classical
set_option autoImplicit false
noncomputable section

theorem finite_law : IsFiniteMeasure law := ⟨by
  rw [law,Measure.restrict_apply_univ,Real.volume_Ioc]
  finiteness⟩

variable {q J : ℕ → ℕ} {ρ : ℕ → ℝ}

def reject (q : ℕ → ℕ) (ρ : ℕ → ℝ) (k j : ℕ) : Set (ℝ × ℝ) :=
  {p | Returns.Band p.1 ∧ ¬ Screen k (scale ρ j) (marks (orbit q ρ p) (q j-1))}

theorem reject_event (q : ℕ → ℕ) (ρ : ℕ → ℝ) (k j : ℕ) :
    MeasurableSet (reject q ρ k j) :=
  band_event.inter (word_event q ρ (q j-1) (Screen k (scale ρ j))).compl

theorem no_reject (d : Cubic q) (e : Returns.Radii ρ) (r : ∀ i, ρ i ≤ 1/2)
    (h : Fast (fun n => scale ρ (J n))) (k : ℕ) :
    ∀ᵐ p ∂law.prod law, ∀ᶠ n in atTop, p ∉ reject q ρ k (J n) := by
  have := finite_law
  have joint : ∀ᵐ p ∂law.prod law, Returns.Band p.1 →
      Envelope q J (orbit q ρ p) (fun i => scale ρ (J i)) := by
    apply (Measure.ae_prod_iff_ae_ae (conditional_event q J ρ _)).mpr
    filter_upwards [primary_law d e r h] with z P
    by_cases hz : Returns.Band z
    · filter_upwards [balance d e r h P (carrier47 hz)] with b a
      intro _
      apply (envelope_iff h).mpr
      simpa only [orbit,zero_delay] using a
    exact Eventually.of_forall fun _ f => (hz f).elim
  filter_upwards [joint,Measure.quasiMeasurePreserving_snd.ae generic] with p g ap
  by_cases a : Returns.Band p.1
  · have f := sparse (pilots_far d (Slow q ρ p.1)) (ordinary_far (B:=arc p.1) (q:=q) e ap)
    change ∀ D, ∃ B, ∀ k, Sparse (marks (source q (Slow q ρ p.1) (arc p.1) ρ p.2) k) B D at f
    simp only [zero_delay] at f
    filter_upwards [standard_screen k h ((envelope_iff h).mp (g a)) f] with n s
    exact fun z => z.2 s
  exact Eventually.of_forall fun _ z => a z.1

def Calendar (q : ℕ → ℕ) (ρ : ℕ → ℝ) (J : ℕ → ℕ) :=
  ∀ k, k ≤ J k ∧ law.prod law (reject q ρ k (J k)) < ENNReal.ofReal (1 / level k)

theorem calendar_exists (d : Cubic q) (e : Returns.Radii ρ) (r : ∀ i, ρ i ≤ 1/2)
    (inf : Diverges ρ) : ∃ J, Calendar q ρ J := by
  have := finite_law
  obtain ⟨J,t,h⟩ := checkpoints inf
  have a : ∀ k, ∃ j, k ≤ j ∧ law.prod law (reject q ρ k j) < ENNReal.ofReal (1 / level k) := by
    intro k
    have u := late (fun n => reject_event q ρ k (J n)) (no_reject d e r h k)
    obtain ⟨i,p,z⟩ := ((t.eventually (eventually_ge_atTop k)).and
      (u.eventually_lt_const (ENNReal.ofReal_pos.mpr (one_div_pos.mpr (level_pos k))))).exists
    exact ⟨J i,p,z⟩
  exact ⟨fun k => Nat.find (a k),fun k => Nat.find_spec (a k)⟩

theorem Calendar.success (j : Calendar q ρ J) :
    ∀ᵐ p ∂law.prod law, ∀ᶠ k in atTop, p ∉ reject q ρ k (J k) := by
  apply ae_eventually_notMem
  apply ne_top_of_le_ne_top _ (tsum_le_tsum (f:=fun k => law.prod law (reject q ρ k (J k)))
    (g:=fun k => ENNReal.ofReal (1 / level k)) (fun k => (j k).2.le))
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => (one_div_pos.mpr (level_pos k)).le) level_sum]
  exact ENNReal.ofReal_ne_top

end
end Erdos332.Flux.Law

/-! ## Fixed -/

/-! A genuinely lower-complexity sufficient test, F-sigma even with
unbounded L and m, covering the whole divergent family for a given law. -/
namespace Erdos332.Flux.Law
open MeasureTheory Set intervalIntegral Filter Topology
open scoped Classical
set_option autoImplicit false
noncomputable section

variable {q J N b : ℕ → ℕ} {ρ w v : ℕ → ℝ} {K : ℝ} {X A Y : Set ℕ} {t z : ℕ}

def Protect (q N b : ℕ → ℕ) (X : Set ℕ) (v : ℕ → ℝ) :=
  ∀ m : ℕ, 0 < m → ∀ K : ℝ, 0 ≤ K → K < 16*m →
    ∀ A : Set ℕ, Allow q X A v K → Scheduled N b A 47 m

theorem Calendar.protects (j : Calendar q ρ J)
    (e : Returns.Radii ρ) :
    ∀ᵐ p ∂law.prod law, Returns.Band p.1 →
    Protect q (fun k => q (J k)-1) (fun k => lid k (scale ρ (J k)))
      (orbit q ρ p) (scale ρ) := by
  filter_upwards [j.success] with p g
  intro l m u K _ a A h
  obtain ⟨R,x,y⟩ := exists_between a
  have t : Tendsto J atTop atTop := tendsto_atTop_mono (fun k => (j k).1) tendsto_id
  refine ⟨by decide,u,?_⟩
  filter_upwards [g,t.eventually (h R x),(quota_inf m).eventually_const_lt y,
    eventually_ge_atTop m] with k r c f w
  intro s o
  have pass : Screen k (scale ρ (J k)) (marks (orbit q ρ p) (q (J k)-1)) :=
    Classical.byContradiction fun h => r ⟨l,h⟩
  have z : 0 ≤ scale ρ (J k) := Finset.sum_nonneg fun i _ => pow_nonneg (e.1 _).le _
  exact pass.stage u (by omega) o (c.trans (mul_le_mul_of_nonneg_right f.le z))

theorem Protect.shift {C : ℝ}
    (a : ∀ i, v (t+i)=C+w i) (h : Tendsto w atTop atTop)
    (s : ∀ x ≥ z, x ∈ X ↔ x ∈ Y) (g : Protect (skip q t) N b X w) :
    Protect q N b Y v := by
  intro m p K l u A bgt
  apply g m p K l u
  intro R r
  obtain ⟨F,u,f⟩ := exists_between r
  filter_upwards [(Erdos332.Flux.Law.shift t).eventually (bgt F u),
    h.eventually (eventually_gt_atTop ((F*C+z)/(R-F)))] with j e d
  have t1 : damage (skip q t) X A j ≤ damage q Y A (t+j) + z := damage_tail s A _
  have t2 : (damage (skip q t) X A j:ℝ) ≤ damage q Y A (t+j) + (z:ℝ) := by exact_mod_cast t1
  change (damage q Y A (t+j):ℝ) ≤ F * v (t+j) at e
  rw [a] at e
  linarith [(div_lt_iff₀ (sub_pos.mpr f)).mp d]

theorem fixed_plan (d : Cubic q) (e : Returns.Radii ρ) (inf : Diverges ρ) :
    ∃ N b : ℕ → ℕ, ∀ᵐ p ∂law.prod law, Returns.Band p.1 →
      Protect q N b (data q ρ p.1 p.2) (scale ρ) := by
  obtain ⟨t,r⟩ := (e.2.2.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2))).exists
  have y : ∀ i, skip ρ t i ≤ 1/2 := fun _ => (e.2.1 (Nat.le_add_right _ _)).trans r.le
  have a : ∀ i, scale ρ (t+i)=scale ρ t + scale (skip ρ t) i := by
    intro i; simp only [scale,Finset.sum_range_add,skip]
  have z := skip_inf inf a
  obtain ⟨J,c⟩ := calendar_exists (skip_clock d t) (skip_radii e t) y z
  refine ⟨fun k => skip q t (J k)-1,fun k => lid k (scale (skip ρ t) (J k)),?_⟩
  filter_upwards [c.protects (skip_radii e t)] with p k
  intro l
  have v := tail_source d e t (Slow q ρ p.1) (arc p.1) p.2
  change ∀ x ≥ q t, x ∈ source (skip q t) (Slow (skip q t) (skip ρ t) p.1)
    (arc p.1) (skip ρ t) p.2 ↔ x ∈ source q (Slow q ρ p.1) (arc p.1) ρ p.2 at v
  simp only [zero_delay] at v
  rw [data_eq d e]
  exact Protect.shift a z v (k l)

end
end Erdos332.Flux.Law

/-! ## Topology -/

/-! A countable union of closed sets of binary sequences. The countable
index ranges over both parameters and the start of the final tail. -/
namespace Erdos332.Flux.Law
open MeasureTheory Set intervalIntegral Filter Topology
open scoped Classical
set_option autoImplicit false
noncomputable section

def tape (w : ℕ → Bool) : Set ℕ := {i | w i = true}

theorem finite_closed (n : ℕ) (p : Finset ℕ → Prop) :
    IsClosed {w : ℕ → Bool | p (marks (tape w) n)} := by
  apply isOpen_compl_iff.mp
  apply isOpen_iff_mem_nhds.mpr
  intro w h
  have same : ∀ᶠ u in 𝓝 w, ∀ i ∈ Finset.Iic n, u i = w i := by
    refine (eventually_all_finite (Finset.Iic n).finite_toSet).mpr (fun i _ => ?_)
    exact (continuous_apply i).continuousAt
      ((isOpen_discrete {w i}).mem_nhds (mem_singleton _))
  filter_upwards [same] with v t
  have a : marks (tape v) n = marks (tape w) n := by
    ext i
    by_cases c : i ≤ n
    · simp [mem_marks,tape,t i (Finset.mem_Iic.mpr c)]
    simp [mem_marks,c]
  intro j
  apply h
  change p (marks (tape w) n)
  rw [← a]
  exact j

def cell (N b : ℕ → ℕ) (u : ℕ × ℕ × ℕ) :=
  {w : ℕ → Bool | 0 < u.1 ∧ 0 < u.2.1 ∧ ∀ k ≥ u.2.2, ∀ s < u.1,
    Stage (marks (tape w) (N k)) u.1 u.2.1 s k (k+u.2.1) (b k)}

theorem cell_closed (N b : ℕ → ℕ) (u : ℕ × ℕ × ℕ) :
    IsClosed (cell N b u) := by
  by_cases a : 0 < u.1
  · by_cases c : 0 < u.2.1
    · simp only [cell,a,c,true_and,ofPred_forall]
      exact isClosed_iInter fun k => isClosed_iInter fun _ =>
        isClosed_iInter fun s => isClosed_iInter fun _ =>
        finite_closed (N k) (fun S => Stage S u.1 u.2.1 s k (k+u.2.1) (b k))
    simp [cell,c]
  simp [cell,a]

theorem f_sigma (N b : ℕ → ℕ) :
    ∃ C : ℕ × ℕ × ℕ → Set (ℕ → Bool), (∀ u, IsClosed (C u)) ∧
      {w | Answer N b (tape w)} = ⋃ u, C u := by
  refine ⟨cell N b,cell_closed N b,?_⟩
  ext w
  simp only [Answer,Scheduled,mem_ofPred_eq,mem_iUnion,cell,eventually_atTop]
  constructor
  · rintro ⟨L,m,a,c,k,y⟩
    exact ⟨(L,m,k),a,c,y⟩
  rintro ⟨⟨L,m,k⟩,a,c,y⟩
  exact ⟨L,m,a,c,k,y⟩

end
end Erdos332.Flux.Law

/-! ## Subword -/

/-! Any schedule can be defeated by thinning any word without losing
a single recurrent difference. -/
namespace Erdos332.Flux.Law
open MeasureTheory Set intervalIntegral Filter Topology
open scoped Classical
set_option autoImplicit false
noncomputable section

theorem over_stage {S : Finset ℕ} {L m s k H b : ℕ}
    (p : Stage S L m s k H b) : k < S.card := by
  obtain ⟨i,_,x⟩ := p.many (U:=Finset.range m)
    (Finset.range_mono (by have := p.1;omega)) (Finset.card_range _)
  rw [count] at x
  exact x.trans_le (Finset.card_le_card fun _ h => (lost h).1)

theorem subword (N b : ℕ → ℕ) (X : Set ℕ) :
    ∃ Y ⊆ X, D_A Y = D_A X ∧ ¬ Answer N b Y := by
  let T (i : ℕ) := (∑ k ∈ Finset.range (2*i+2), N k)+1
  obtain ⟨Y,y,s,f,w,h⟩ := batch_cover X T
  refine ⟨Y,y,s,?_⟩
  rintro ⟨L,m,p,_,e⟩
  obtain ⟨k,t⟩ := e.exists
  have v := over_stage (t 0 p)
  have st : marks Y (N k) ⊆ (Finset.range (k/2)).biUnion f := by
    intro x h'
    obtain ⟨a,c⟩ := mem_marks.mp h'
    obtain ⟨i,r,z⟩ := h x c
    have low : i < k/2 := by
      by_contra! p
      have l : N k ≤ ∑ j ∈ Finset.range (2*i+2), N j :=
        Finset.single_le_sum (f:=N) (fun _ _ => Nat.zero_le _)
          (Finset.mem_range.mpr (by omega))
      unfold T at r
      omega
    exact Finset.mem_biUnion.mpr ⟨i,Finset.mem_range.mpr low,z⟩
  have ub : (marks Y (N k)).card ≤ (k/2)*2 :=
    ((Finset.card_le_card st).trans Finset.card_biUnion_le).trans
      ((Finset.sum_le_sum (fun i _ => w i)).trans (by simp))
  omega

end
end Erdos332.Flux.Law

/-! ## Main -/

/-! The fixed-schedule answer and its application. The same schedule
works for every edit allowance and for the entire parameter rectangle,
outside one null set. -/
namespace Erdos332.Schedule
open MeasureTheory Set Filter Topology Flux Flux.Law
open scoped Classical
set_option autoImplicit false
noncomputable section

def erdos_332.answer (N b : ℕ → ℕ) : Set ℕ → Prop := Answer N b

theorem erdos_332 (N b : ℕ → ℕ) (A : Set ℕ) :
    erdos_332.answer N b A → HasBoundedGaps (D_A A) := Answer.sufficient N b A

theorem apply_plan (q : ℕ → ℕ) (ρ : ℕ → ℝ)
    (lo : 2 ≤ q 0) (grow : ∀ i, (q i)^3 ≤ q (i+1))
    (p : ∀ i, 0 < ρ i) (decr : Antitone ρ) (null : Tendsto ρ atTop (𝓝 0))
    (inf : Tendsto (fun J => ∑ i ∈ Finset.range J, (ρ i)^3) atTop atTop) :
    ∃ N b : ℕ → ℕ, ∀ᵐ z ∂law.prod law, 1/500 ≤ z.1 → z.1 ≤ 1/499 →
      let X := data q ρ z.1 z.2
      (Scheduled N b X 47 1 ∧ Width X 47) ∧
      (∃ Y ⊆ X, D_A Y = D_A X ∧ ¬ erdos_332.answer N b Y) ∧
      ∀ m : ℕ, 0 < m → ∀ K : ℝ, 0 ≤ K → K < 16*m → ∀ A : Set ℕ,
        (∀ R : ℝ, K < R → ∀ᶠ J in atTop,
          (flips A X (q J) : ℝ) ≤ R * ∑ i ∈ Finset.range J, (ρ i)^3) →
        Scheduled N b A 47 m ∧ erdos_332.answer N b A ∧
          HasBoundedGaps (D_A A) ∧ Width A (m*47) := by
  have d : Cubic q := ⟨lo,grow⟩
  have e : Returns.Radii ρ := ⟨p,decr,null⟩
  obtain ⟨N,b,g⟩ := fixed_plan d e inf
  refine ⟨N,b,?_⟩
  filter_upwards [g] with z h
  intro l r X
  have a : Protect q N b X (scale ρ) := h ⟨l,r⟩
  have t : Scheduled N b X 47 1 := by
    refine a 1 (by decide) 0 le_rfl (by norm_num) X (fun R s =>
      Eventually.of_forall fun j => ?_)
    have v : 0 ≤ scale ρ j := Finset.sum_nonneg fun i _ => pow_nonneg (p _).le _
    simpa [damage,edits] using mul_nonneg s.le v
  refine ⟨⟨t,by simpa [Width] using t.test.width⟩,subword N b X,?_⟩
  intro m mp K k u A s
  have v := a m mp K k u A (by simpa only [Allow,Budget,damage_eq d,scale] using s)
  have w : erdos_332.answer N b A := ⟨47,m,v⟩
  exact ⟨v,w,erdos_332 N b A w,v.test.width⟩

theorem moving_holes {q : ℕ → ℕ} {ρ : ℕ → ℝ}
    (d : Cubic q) (e : Returns.Radii ρ) (inf : Diverges ρ) :
    ∃ N b : ℕ → ℕ, ∀ᵐ α ∂law, Returns.Band α → ∀ᵐ β ∂law,
      let X := data q ρ α β
      Protect q N b X (scale ρ) ∧
      ∀ F : Finset ℕ, ∃ A ⊆ X, Allow q X A (scale ρ) (16*F.card) ∧
        Scheduled N b A 47 (F.card+1) ∧ Width A ((F.card+1)*47) ∧
        ∀ s ∈ F, ((s:ℤ)+1) ∉ D_A A := by
  have := finite_law
  obtain ⟨N,b,g⟩ := fixed_plan d e inf
  refine ⟨N,b,?_⟩
  filter_upwards [Measure.ae_ae_of_ae_prod g,blind d e inf] with a p t
  intro z
  filter_upwards [p,t z] with y h k
  intro X
  have r : Protect q N b X (scale ρ) := h z
  refine ⟨r,?_⟩
  intro F
  obtain ⟨A,u,v,l⟩ := k.2.1 F
  have w := r (F.card+1) (by omega) _ (by positivity)
    (by push_cast;linarith) A v
  exact ⟨A,u,v,w,w.test.width,l⟩

end
end Erdos332.Schedule

import Excursions332
import Adversary332

/-! # Exact binary markings for an alternating excursion

The output bit at n indicates membership in the selected subsequence.
All selected positions, in order, must be the endpoints of the witness.
The prefix convention constrains the whole output through position n,
including for anticipation schedules with arbitrary downward jumps.
-/

noncomputable section
namespace Erdos332.Select
open Set Staircase Anticipation
open scoped Classical
set_option autoImplicit false

structure Trace (a w : Tape) (x y : ℕ → ℕ) : Prop where
  pairs : ∀ i, x i ∈ ones a ∧ y i ∈ ones a ∧ x i < y i ∧ y i < x (i+1)
  marks : ∀ n, w n = true ↔ ∃ i, n = x i ∨ n = y i

structure Witness (a w : Tape) (x y : ℕ → ℕ) (C : ℕ) : Prop extends Trace a w x y where
  change : ∀ i, y (i+1) + x i ≤ x (i+1) + y i + C ∧
                y i + x (i+1) ≤ x i + y (i+1) + C
  low : ∀ N, ∃ i ≥ N, y i ≤ x i + C
  high : ∀ B, ∃ i, x i + B < y i

def Selects (a w : Tape) (C : ℕ) : Prop := ∃ x y, Witness a w x y C

def PrefixReads (h : ℕ → ℕ) (F : Tape → Tape) : Prop :=
  ∀ a b n, agree (n+h n+1) a b → agree (n+1) (F a) (F b)

/-- A bound C is supplied once for the whole promised class. -/
def Known (h : ℕ → ℕ) (C : ℕ) : Prop :=
  ∃ F : Tape → Tape, PrefixReads h F ∧ ∀ a, Bound (ones a) C → Selects a (F a) C

theorem selects_iff (a : Tape) (C : ℕ) :
    (∃ w, Selects a w C) ↔ Excursions (ones a) C := by
  constructor
  · rintro ⟨_,x,y,h⟩
    exact ⟨x,y,h.pairs,h.change,h.low,h.high⟩
  · rintro ⟨x,y,hc,hd,hl,hh⟩
    exact ⟨fun n => decide (∃ i, n = x i ∨ n = y i),x,y,
           ⟨⟨hc,fun n => decide_eq_true_iff⟩,hd,hl,hh⟩⟩

variable {a b w v : Tape} {x y u t : ℕ → ℕ} {C K n : ℕ}

theorem Trace.inc (h : Trace a w x y) : StrictMono x :=
  strictMono_nat_of_lt_succ fun i => (h.pairs i).2.2.1.trans (h.pairs i).2.2.2

theorem Trace.first (h : Trace a w x y) {r : ℕ} (hr : w r = true) : x 0 ≤ r := by
  obtain ⟨i,hi⟩ := (h.marks r).mp hr
  have := h.inc.monotone (Nat.zero_le i)
  have := (h.pairs i).2.2.1
  omega

theorem Trace.after_x (h : Trace a w x y) (i : ℕ) {r : ℕ} (hr : w r = true)
    (hi : x i < r) : y i ≤ r := by
  obtain ⟨j,hj⟩ := (h.marks r).mp hr
  rcases lt_trichotomy j i with hj'|rfl|hj'
  · have := h.inc.monotone (show j+1 ≤ i from hj')
    have := (h.pairs j).2.2
    omega
  · omega
  · have := h.inc.monotone (show i+1 ≤ j from hj')
    have := (h.pairs i).2.2
    have := (h.pairs j).2.2
    omega

theorem Trace.after_y (h : Trace a w x y) (i : ℕ) {r : ℕ} (hr : w r = true)
    (hi : y i < r) : x (i+1) ≤ r := by
  obtain ⟨j,hj⟩ := (h.marks r).mp hr
  rcases lt_trichotomy j i with hj'|rfl|hj'
  · have := h.inc.monotone (show j+1 ≤ i from hj')
    have := (h.pairs j).2.2
    have := (h.pairs i).2.2
    omega
  · have := (h.pairs j).2.2
    omega
  · have := h.inc.monotone (show i+1 ≤ j from hj')
    have := (h.pairs j).2.2
    omega

/-- Endpoints already reported in a prefix cannot be reparsed by changing
the rest of the output. -/
theorem Trace.align (h : Trace a w x y) (g : Trace b v u t) (e : agree n w v) (i : ℕ) :
    (x i < n → u i = x i) ∧ (y i < n → t i = y i) := by
  have xv (j : ℕ) (hj : x j < n) : v (x j) = true :=
    (e _ hj).symm.trans ((h.marks _).mpr ⟨j,Or.inl rfl⟩)
  have yv (j : ℕ) (hj : y j < n) : v (y j) = true :=
    (e _ hj).symm.trans ((h.marks _).mpr ⟨j,Or.inr rfl⟩)
  have uw (j : ℕ) (hj : u j < n) : w (u j) = true :=
    (e _ hj).trans ((g.marks _).mpr ⟨j,Or.inl rfl⟩)
  have tw (j : ℕ) (hj : t j < n) : w (t j) = true :=
    (e _ hj).trans ((g.marks _).mpr ⟨j,Or.inr rfl⟩)
  suffices hx : ∀ j ≤ i, x j < n → u j = x j by
    refine ⟨hx i le_rfl,fun hi => ?_⟩
    have hxy := (h.pairs i).2.2.1
    have hux := hx i le_rfl (by omega)
    have h₁ := g.after_x i (yv i hi) (by omega)
    have := (g.pairs i).2.2.1
    have h₂ := h.after_x i (tw i (by omega)) (by omega)
    omega
  intro j _
  induction j with
  | zero =>
    intro h₀
    have h₁ := g.first (xv 0 h₀)
    exact le_antisymm h₁ (h.first (uw 0 (h₁.trans_lt h₀)))
  | succ j ih =>
    intro hj
    have := (h.pairs j).2.2
    have := (g.pairs j).2.2
    have hx := ih (by omega)
    have h₁ := g.after_x j (yv j (by omega)) (by omega)
    have h₂ := h.after_x j (tw j (by omega)) (by omega)
    have h₃ := g.after_y j (xv (j+1) hj) (by omega)
    have h₄ := h.after_y j (uw (j+1) (by omega)) (by omega)
    omega

end Erdos332.Select

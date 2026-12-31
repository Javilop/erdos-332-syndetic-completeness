import LawSwitch

/-! Deadlines are computed without the tape. Any prescribed unbounded
integer resource can be used, on dates fixed independently of the input. -/
namespace Erdos332.Quota.Law
set_option autoImplicit false

def advance (n u : ℕ) := after (after u (offer n).flatten) (reserve n).flatten
def clock : ℕ → ℕ
  | 0 => advance 0 0
  | n+1 => advance (n+1) (clock n)

theorem clock_grows : StrictMono clock := by
  apply strictMono_nat_of_lt_succ
  intro n
  exact lt_trans (after_ge _ _) (after_ge _ _)

theorem indices (n : ℕ) :
    (∀ i ∈ (offer n).flatten, i < clock n) ∧ (∀ i ∈ (reserve n).flatten, i < clock n) := by
  have hh (u : ℕ) :
      (∀ i ∈ (offer n).flatten, i < advance n u) ∧ (∀ i ∈ (reserve n).flatten, i < advance n u) :=
    ⟨fun _ hi => lt_trans (after_gt hi u) (after_ge _ _),fun _ hi => after_gt hi _⟩
  cases n with
  | zero => exact hh 0
  | succ n => exact hh (clock n)

theorem arms (b : Tape) (n : ℕ) : output b n = offer n ∨ output b n = reserve n := by
  unfold output
  split <;> simp

theorem finite_row (b : Tape) (n : ℕ) (i : ℕ) (h : i ∈ (output b n).flatten) :
    i < clock n := by
  rcases arms b n with he|he
  · rw [he] at h
    exact (indices n).1 _ h
  rw [he] at h
  exact (indices n).2 _ h

theorem output_same {b c : Tape} {n : ℕ} (h : ∀ i ≤ n, b i = c i) :
    output b n = output c n := by
  have he : isRecord b n = isRecord c n := by
    apply Bool.eq_iff_iff.mpr
    rw [gate,gate,h n le_rfl]
    refine and_congr_right (fun _ => ⟨?_,?_⟩)
    · intro hb i hi hx
      exact hb i hi ((h i hi.le).trans hx)
    intro hc i hi hx
    exact hc i hi ((h i hi.le).symm.trans hx)
  unfold output
  rw [he]

theorem causal {a c : Tape} {n : ℕ} (h : ∀ i < clock n, a i = c i) : board a n = board c n := by
  apply output_same
  intro i hi
  apply test_same
  exact fun j hj => h j (lt_of_lt_of_le ((indices i).1 j hj) (clock_grows.monotone hi))

def unlimited (b : ℕ → ℕ) : Prop := ∀ K, ∃ n, K ≤ b n

theorem choose_dates {b : ℕ → ℕ} (hb : unlimited b) :
    ∃ f : ℕ → ℕ, StrictMono f ∧ ∀ n, clock n ≤ f n ∧ n+1 ≤ b (f n) := by
  have late (K u : ℕ) : ∃ n ≥ u, K ≤ b n := by
    obtain ⟨C,hC⟩ := ((Set.finite_Iic u).image b).bddAbove
    obtain ⟨n,hn⟩ := hb (C+K+1)
    refine ⟨n,?_,by omega⟩
    by_contra hu
    have hh : b n ≤ C := hC ⟨_,le_of_not_ge hu,rfl⟩
    omega
  choose pick h using late
  let f : ℕ → ℕ := Nat.rec (pick 1 (clock 0)) (fun k u => pick (k+2) (u+1+clock (k+1)))
  refine ⟨f, strictMono_nat_of_lt_succ (fun i => ?_),?_⟩
  · have hh := (h (i+2) (f i+1+clock (i+1))).1
    change f i < pick (i+2) (f i+1+clock (i+1))
    omega
  intro n
  cases n with
  | zero => exact h 1 (clock 0)
  | succ k =>
    obtain ⟨h1,h2⟩ := h (k+2) (f k+1+clock (k+1))
    exact ⟨le_trans (Nat.le_add_left _ _) h1,h2⟩

end Erdos332.Quota.Law

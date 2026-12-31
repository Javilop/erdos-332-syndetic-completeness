import LawBudget

/-! Time rescaling. At a selected date only the previous answers need
to be retained. The time and the budgets do not depend on these answers. -/
namespace Erdos332.Quota.Law
set_option autoImplicit false

def grows (w : ℕ → ℕ) : Prop := ∀ K, ∃ N, ∀ n ≥ N, K ≤ w n

def room (b w f : ℕ → ℕ) : Prop :=
  StrictMono f ∧ ∀ n, clock n ≤ f n ∧ n+1 ≤ b (f n) ∧ ∀ i ≥ f n, 2^(n+1) ≤ w i

theorem unbounded_tail {b : ℕ → ℕ} (h : unlimited b) (K u : ℕ) :
    ∃ n ≥ u, K ≤ b n := by
  obtain ⟨C,hC⟩ := ((Set.finite_Iic u).image b).bddAbove
  obtain ⟨n,hn⟩ := h (C+K+1)
  refine ⟨n,?_,by omega⟩
  by_contra hu
  have hh : b n ≤ C := hC ⟨_,le_of_not_ge hu,rfl⟩
  omega

theorem slow_dates {b w : ℕ → ℕ} (hb : unlimited b) (hw : grows w) :
    ∃ f, room b w f := by
  choose N hN using hw
  choose pick h1 h2 using unbounded_tail hb
  let d (n : ℕ) := clock n + N (2^(n+1))
  let f : ℕ → ℕ := Nat.rec (pick 1 (d 0)) (fun k u => pick (k+2) (u+1+d (k+1)))
  have he (n : ℕ) : d n ≤ f n ∧ n+1 ≤ b (f n) := by
    cases n with
    | zero => exact ⟨h1 _ _,h2 _ _⟩
    | succ k =>
      exact ⟨(Nat.le_add_left (d (k+1)) (f k+1)).trans
        (h1 (k+2) _),h2 (k+2) (f k+1+d (k+1))⟩
  refine ⟨f,strictMono_nat_of_lt_succ (fun i => ?_),?_⟩
  · exact lt_of_lt_of_le (by omega : f i < f i+1+d (i+1)) (h1 (i+2) _)
  intro n
  have hh := (he n).1
  unfold d at hh
  exact ⟨by omega,(he n).2,fun i hi => hN _ _ (by omega)⟩

def savedBits (b : Tape) (n i : ℕ) := if i ≤ n then b i else false

theorem history (b : Tape) (n : ℕ) : output (savedBits b n) n = output b n :=
  output_same fun _ hi => ite_eq_left hi

theorem slow_cover {b w : ℕ → ℕ} (hb : unlimited b) (hw : grows w) :
    ∃ f, room b w f ∧ (∀ a n, (board a n).length ≤ b (f n)) ∧
      (∀ a n, ∀ i ∈ (board a n).flatten, i < f n) ∧
      (∀ a n, board a n = output (savedBits (readBit a) n) n) ∧
      (∀ A, erdos_332.answer A ↔ HasBoundedGaps (D_A A)) := by
  obtain ⟨f,hf⟩ := slow_dates hb hw
  refine ⟨f,hf,?_,?_,fun a n => (history _ _).symm,direct⟩
  · exact fun a n => (form (readBit a) n).2.1.le.trans ((depth_bounds _ _).2.trans (hf.2 n).2.1)
  exact fun a n i hi => lt_of_lt_of_le (finite_row _ n i hi) (hf.2 n).1

end Erdos332.Quota.Law

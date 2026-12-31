import QuotaRule

/-! Any family of inputs and any upward closed goal about their positive
recurring sets. In this theorem, translations can vary, tolerance is zero. -/
namespace Erdos332.Quota
set_option autoImplicit false

def recurrent (A : Set ℕ) : Set ℕ := {d | 0 < d ∧ (d : ℤ) ∈ D_A A}
def survives (T : Set ℕ) : Set ℕ := {d | 0 < d ∧ d ∉ T}

theorem exact_remainder (A : Set ℕ) : survives (missing A) = recurrent A := by
  ext d
  change (0 < d ∧ ¬(0 < d ∧ (d : ℤ) ∉ D_A A)) ↔ (0 < d ∧ (d : ℤ) ∈ D_A A)
  exact ⟨fun h => ⟨h.1,Classical.byContradiction fun hn => h.2 ⟨h.1,hn⟩⟩,
    fun h => ⟨h.1,fun hf => hf.2 h.2⟩⟩

theorem fixed_is_move {e L : ℕ → ℕ} {A : Set ℕ} (hm : meets e L A) :
    moved e L A := by
  intro k hk
  obtain ⟨N,hN⟩ := hm k hk
  refine ⟨N,fun n hn => ⟨0,?_⟩⟩
  have he : {i | e i + 0 ∈ A} = e ⁻¹' A := by ext i; simp
  rw [he]
  exact hN _ hn

variable {ι : Type*}

def goalTest (E L : ι → ℕ → ℕ) (Q : (ι → Set ℕ) → Prop) : Prop :=
  ∀ T : ι → Set ℕ, (∀ i, positive (T i) ∧ fits (E i) (L i) (T i)) →
    Q (fun i => survives (T i))

theorem goal_needed (E L : ι → ℕ → ℕ) (he : ∀ i, StrictMono (E i))
    (Q : (ι → Set ℕ) → Prop) (hq : Monotone Q)
    (h : ∀ A : ι → Set ℕ, (∀ i, meets (E i) (L i) (A i)) → Q (fun i => recurrent (A i))) :
    goalTest E L Q := by
  intro T ht
  choose A ha using fun i => realize (he i) (ht i).1 (ht i).2
  have hin : (fun i => recurrent (A i)) ≤ (fun i => survives (T i)) := by
    intro i d hd
    exact ⟨hd.1,fun hh => (ha i).2.2 d hh hd.2⟩
  exact hq hin (h A fun i => (ha i).2.1)

theorem goal_applies (E L : ι → ℕ → ℕ) (he : ∀ i, StrictMono (E i))
    (Q : (ι → Set ℕ) → Prop) (h : goalTest E L Q)
    (A : ι → Set ℕ) (ha : ∀ i, moved (E i) (L i) (A i)) :
    Q (fun i => recurrent (A i)) := by
  have hx := h (fun i => missing (A i)) (fun i => ⟨fun _ hd => hd.1,
    capacity_on_moves (he i) (ha i) (fun _ hd => hd.2)⟩)
  simpa only [exact_remainder] using hx

theorem all_moves (E L : ι → ℕ → ℕ) (he : ∀ i, StrictMono (E i))
    (Q : (ι → Set ℕ) → Prop) (hq : Monotone Q) :
    goalTest E L Q ↔ ∀ A : ι → Set ℕ, (∀ i, moved (E i) (L i) (A i)) →
      Q (fun i => recurrent (A i)) :=
  ⟨goal_applies E L he Q,fun h => goal_needed E L he Q hq
    (fun A ha => h A (fun i => fixed_is_move (ha i)))⟩

theorem all_fixed (E L : ι → ℕ → ℕ) (he : ∀ i, StrictMono (E i))
    (Q : (ι → Set ℕ) → Prop) (hq : Monotone Q) :
    goalTest E L Q ↔ ∀ A : ι → Set ℕ, (∀ i, meets (E i) (L i) (A i)) →
      Q (fun i => recurrent (A i)) :=
  ⟨fun h A ha => goal_applies E L he Q h A (fun i => fixed_is_move (ha i)),
    goal_needed E L he Q hq⟩

end Erdos332.Quota

import CoreCost

/-! What bounded local certificates cannot do, even on the ternary catalogue. -/
namespace Erdos332.Probe
open Set Erdos332.Patch
open scoped Classical
noncomputable section
set_option autoImplicit false

def finiteFailure (P : Set ℕ → Prop) :=
  ∀ F ⊆ C, F.Finite → ¬P F → ∃ R : ℕ, ∀ A ⊆ C,
    (∀ x ≤ R, x ∈ A ↔ x ∈ F) → ¬P A

theorem finite_bad {F : Set ℕ} (hf : F.Finite) : ¬ HasBoundedGaps (D_A F) := by
  rintro ⟨_,_,h⟩
  obtain ⟨d,hd,_⟩ := h 0
  obtain ⟨B,hB⟩ := hf.bddAbove
  obtain ⟨x,_,hx,_,hl,_⟩ := (mem_iff _ _).mp hd (B+1)
  have := hB hx
  omega

def augment (a : ℕ → Set ℕ → ℕ) : ℕ → Set ℕ
  | 0 => ∅
  | i+1 => let F := augment a i
           insert (a i F) (insert (a i F+stride i) F)

theorem augment_mono (a : ℕ → Set ℕ → ℕ) : Monotone (augment a) := by
  apply monotone_nat_of_le_succ
  intro i x hx
  rw [augment]
  exact Or.inr (Or.inr hx)

theorem finite_limit (P : ℕ → Set ℕ → Prop)
    (hs : ∀ i A, A ⊆ C → P i A → HasBoundedGaps (D_A A))
    (hf : ∀ i, finiteFailure (P i)) :
    ∃ A ⊆ C, (∀ z : ℤ, z ∈ D_A A) ∧ ∀ i, ¬P i A := by
  have cap (i : ℕ) (F : Set ℕ) : ∃ R : ℕ, i ≤ R ∧
      (F ⊆ C → F.Finite → (∀ x ∈ F, x ≤ R) ∧
        ∀ A ⊆ C, (∀ x ≤ R, x ∈ A ↔ x ∈ F) → ¬P i A) := by
    by_cases h : F ⊆ C ∧ F.Finite
    · obtain ⟨B,hB⟩ := h.2.bddAbove
      obtain ⟨k,hk⟩ := hf i F h.1 h.2 (fun ht => finite_bad h.2 (hs i F h.1 ht))
      exact ⟨i+B+k,by omega,fun _ _ => ⟨fun x hx => le_trans (hB hx) (by omega),
        fun A ha he => hk A ha (fun x hx => he x (by omega))⟩⟩
    exact ⟨i,le_rfl,fun hc hF => (h ⟨hc,hF⟩).elim⟩
  choose r hr using cap
  choose w hw using slot_exists (finite_room (finite_empty : (∅ : Set ℕ).Finite))
  let a := fun i F => w (stride i) (r i F)
  let S := augment a
  let R := fun i => r i (S i)
  let f := fun i => a i (S i)
  have step (i : ℕ) : S (i+1) = insert (f i) (insert (f i+stride i) (S i)) := rfl
  have grow (i : ℕ) : R i < f i := (hw (stride i) (R i)).1
  have good (i : ℕ) : S i ⊆ C ∧ (S i).Finite := by
    induction i with
    | zero => exact ⟨empty_subset _,finite_empty⟩
    | succ i ih =>
      rw [step]
      have ht := hw (stride i) (R i)
      exact ⟨insert_subset ht.2.1 (insert_subset ht.2.2.1 ih.1),(ih.2.insert _).insert _⟩
  have rise : StrictMono R := by
    apply strictMono_nat_of_lt_succ
    intro i
    exact lt_of_lt_of_le (grow i) (((hr _ _).2 (good (i+1)).1 (good (i+1)).2).1
      (f i) (by rw [step]; simp))
  let A := {x | ∃ i, x ∈ S i}
  have sub : A ⊆ C := by
    rintro x ⟨i,hi⟩
    exact (good i).1 hi
  refine ⟨A,sub,?_,?_⟩
  · have all : bound 1 A := by
      apply controlled (T:=∅)
      · rintro ⟨d,_,hh⟩
        exact hh 0 (by decide)
      intro d hd _
      apply (mem_iff _ _).mpr
      intro N
      let i := Nat.pair (d-1) N
      have hi : stride i = d := by simp [stride,i]; omega
      have hl : N ≤ i := Nat.right_le_pair _ _
      have hfi : i < f i := lt_of_le_of_lt (hr i (S i)).1 (grow i)
      exact ⟨f i+stride i,f i,⟨i+1,by rw [step]; simp⟩,⟨i+1,by rw [step]; simp⟩,
        by omega,by omega,by omega⟩
    intro z
    obtain ⟨d,hd,hl,hu⟩ := all z
    rwa [show z=d by omega]
  · intro i
    apply ((hr i (S i)).2 (good i).1 (good i).2).2 A sub
    intro x hx
    change x ≤ R i at hx
    refine ⟨?_,fun h => ⟨i,h⟩⟩
    rintro ⟨j,hj⟩
    rcases le_total j i with hl|hl
    · exact augment_mono a hl hj
    induction j,hl using Nat.le_induction with
    | base => exact hj
    | succ j hij ih =>
      have hrj : R i ≤ R j := rise.monotone hij
      have hfj := grow j
      rw [step,mem_insert_iff,mem_insert_iff] at hj
      exact ih (hj.resolve_left (by omega) |>.resolve_left (by omega))

end
end Erdos332.Probe

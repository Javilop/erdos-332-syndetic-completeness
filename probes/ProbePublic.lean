import ProbeJoint
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! The ternary catalogue in literal finite sums. -/
namespace Erdos332.Probe
open Set Erdos332.Patch
open scoped Classical
noncomputable section
set_option autoImplicit false

theorem digits_of_fan {x n : ℕ} (h : x ∈ fan 0 n) :
    ∃ E : Finset ℕ, (∀ i ∈ E, i < n) ∧ x = ∑ i ∈ E, (3:ℕ)^i := by
  induction n generalizing x with
  | zero =>
    simp [fan] at h
    exact ⟨∅,by simp,by simp [h]⟩
  | succ n ih =>
    obtain ⟨y,hy,e⟩ := h
    obtain ⟨E,b,yEq⟩ := ih hy
    rcases e with rfl | ⟨_,rfl⟩
    · exact ⟨E,fun i hi => (b _ hi).trans (Nat.lt_succ_self _),yEq⟩
    · have hnot : n ∉ E := fun hn => (Nat.lt_irrefl _ (b _ hn))
      refine ⟨insert n E,?_,by rw [Finset.sum_insert hnot,yEq]⟩
      intro i hi
      rcases Finset.mem_insert.mp hi with rfl|a
      · exact Nat.lt_succ_self _
      exact (b _ a).trans (Nat.lt_succ_self _)

theorem fan_of_digits (E : Finset ℕ) (n : ℕ) (h : ∀ i ∈ E, i < n) :
    (∑ i ∈ E, (3:ℕ)^i) ∈ fan 0 n := by
  induction E using Finset.induction_on_max generalizing n with
  | empty => simpa using startFan 0 n
  | insert x E b ih =>
    have out : x ∉ E := fun hx => Nat.lt_irrefl _ (b _ hx)
    have hx := h x (Finset.mem_insert_self _ _)
    rw [Finset.sum_insert out]
    apply fan_expand (m := x+1) _ hx
    exact ⟨_,ih x b,Or.inr ⟨Nat.zero_le _,rfl⟩⟩


def C : Set ℕ := {x | ∃ E : Finset ℕ, x = ∑ i ∈ E, (3:ℕ)^i}

theorem C_eq : C = ternary := by
  ext x
  constructor
  · rintro ⟨E,rfl⟩
    obtain ⟨n,hn⟩ := E.finite_toSet.bddAbove
    exact ⟨n+1,fan_of_digits E _ (fun i hi => Nat.lt_succ_of_le (hn hi))⟩
  · rintro ⟨n,h⟩
    obtain ⟨E,_,he⟩ := digits_of_fan h
    exact ⟨E,he⟩

def eligible (M : ℕ) (F : Set ℕ) :=
  F.Finite ∧ F ⊆ C ∧ F.ncard ≤ 2*M ∧ ∃ d : ℕ, 0 < d ∧
    ∀ i < M, ∃ x ∈ F, x+(d+i) ∈ F

theorem eligible_iff (M : ℕ) (F : Set ℕ) : eligible M F ↔ F ∈ digitTests M := by
  unfold eligible
  rw [C_eq]
  constructor
  · rintro ⟨hf,hc,hn,d,hd,h⟩
    exact ⟨⟨hf,hn,d,hd,fun i hi => ⟨by omega,h i hi⟩⟩,hc⟩
  · rintro ⟨⟨hf,hn,d,hd,h⟩,hc⟩
    exact ⟨hf,hc,hn,d,hd,fun i hi => (h i hi).2⟩

theorem sharp (M K : ℕ) (hm : 0 < M) :
    (∃ P : ℕ → Set (Set ℕ),
      (∀ i, ∀ F ∈ P i, F.Finite ∧ 2 ≤ F.ncard ∧ F.ncard ≤ K) ∧
      (∀ i, ∀ A, two A (P i) → HasBoundedGaps (D_A A)) ∧
      ∀ A, BanachZero A → bound M A → (∀ k < M, ¬bound k A) →
          ∃ i, two A (P i)) ↔ 2*M ≤ K := by
  constructor
  · rintro ⟨P,hf,hs,h⟩
    by_contra! hK
    obtain ⟨A,hz,hb,hl,hn⟩ := diagonalize M P
      (fun i F he => ⟨(hf i F he).1,(hf i F he).2.1⟩) hs
      (fun i F he => lt_of_le_of_lt (hf i F he).2.2 hK)
    obtain ⟨i,hi⟩ := h A hz hb hl
    exact hn i hi
  intro hK
  refine ⟨fun _ => digitTests M,?_,fun _ => digit_succeeds hm,?_⟩
  · intro _ F he
    have hu := digit_finite hm F he
    exact ⟨hu.1,hu.2,he.1.2.1.trans hK⟩
  · intro A _ h _
    exact ⟨0,digit_accepts _ h⟩

end
end Erdos332.Probe

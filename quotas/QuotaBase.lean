import Criterion
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A one-coordinate observation and the finite deletion test. -/
namespace Erdos332.Quota
open Finset
open scoped Classical
set_option autoImplicit false

noncomputable def hits (B : Set ℕ) (n : ℕ) : ℕ :=
  ((range n).filter (· ∈ B)).card

def meets (e L : ℕ → ℕ) (A : Set ℕ) : Prop :=
  ∀ k : ℕ, 0 < k → ∃ N, ∀ n ≥ N, k * L n ≤ k * hits (e ⁻¹' A) n + n

def free (e : ℕ → ℕ) (T : Set ℕ) (r : ℕ) (I : Finset ℕ) : Prop :=
  ∀ i ∈ I, ∀ j ∈ I, i < j → e j - e i ≤ r → e j - e i ∉ T

def feasible (e L : ℕ → ℕ) (T : Set ℕ) (r k n : ℕ) : Prop :=
  ∃ I ⊆ range n, free e T r I ∧ k * L n ≤ k * I.card + n

def fits (e L : ℕ → ℕ) (T : Set ℕ) : Prop :=
  ∀ r k : ℕ, 0 < k → ∃ N, ∀ n ≥ N, feasible e L T r k n

def avoids (A T : Set ℕ) : Prop :=
  ∀ d ∈ T, (d : ℤ) ∉ D_A A

def positive (T : Set ℕ) : Prop := ∀ d ∈ T, 0 < d

def thick (T : Set ℕ) : Prop :=
  ∀ m : ℕ, 0 < m → ∃ z, 0 < z ∧ ∀ d : ℕ, z ≤ d → d < z+m → d ∈ T

def passes (e L : ℕ → ℕ) : Prop :=
  ∀ T, positive T → thick T → ¬fits e L T

theorem hits_split (B : Set ℕ) {a b : ℕ} (h : a ≤ b) :
    hits B b = hits B a + ((Ico a b).filter (· ∈ B)).card := by
  unfold hits
  have E : range b = range a ∪ Ico a b := by
    ext x
    simp only [mem_union,mem_range,mem_Ico]
    omega
  rw [E,filter_union,card_union_of_disjoint]
  apply disjoint_left.mpr
  intro x hx hy
  exact (not_lt_of_ge (mem_Ico.mp (mem_filter.mp hy).1).1)
    (mem_range.mp (mem_filter.mp hx).1)

theorem hits_mono (B : Set ℕ) : Monotone (hits B) := by
  intro a b h
  rw [hits_split B h]
  omega

theorem hits_loss (B : Set ℕ) {a b : ℕ} (h : a ≤ b) :
    hits B b ≤ hits B a + (b-a) := by
  rw [hits_split B h, ← Nat.card_Ico]
  exact Nat.add_le_add_left (card_filter_le _ _) _

theorem hits_full {I : Finset ℕ} {n : ℕ} (hI : I ⊆ range n)
    (B : Set ℕ) (hB : ∀ i, i ∈ B ↔ i ∈ I) : hits B n = I.card := by
  unfold hits
  apply congrArg Finset.card
  ext i
  exact ⟨fun h => (hB i).mp (mem_filter.mp h).2,
         fun h => mem_filter.mpr ⟨hI h,(hB i).mpr h⟩⟩

theorem enough (e : ℕ → ℕ) (T : Set ℕ) (r : ℕ) (S : Finset ℕ) :
    ∃ B ⊆ S, free e T r B ∧ ∀ I ⊆ S, free e T r I → I.card ≤ B.card := by
  have ne : (S.powerset.filter (free e T r)).Nonempty :=
    ⟨∅,mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _), by simp [free]⟩⟩
  obtain ⟨B,hB,h⟩ := exists_max_image _ Finset.card ne
  exact ⟨B,mem_powerset.mp (mem_filter.mp hB).1,(mem_filter.mp hB).2,
    fun I hI hf => h I (mem_filter.mpr ⟨mem_powerset.mpr hI,hf⟩)⟩

theorem cube (n : ℕ) : ∃ t : ℕ, t^3 ≤ n ∧ n < (t+1)^3 := by
  have ex : ∃ t : ℕ, n < (t+1)^3 :=
    ⟨n,lt_of_lt_of_le (Nat.lt_succ_self n) (Nat.le_self_pow (by decide) _)⟩
  refine ⟨Nat.find ex,?_,Nat.find_spec ex⟩
  by_cases z : Nat.find ex = 0
  · simp [z]
  have h := Nat.find_min ex (show Nat.find ex - 1 < Nat.find ex by omega)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ Nat.find ex)] at h
  exact le_of_not_gt h

end Erdos332.Quota

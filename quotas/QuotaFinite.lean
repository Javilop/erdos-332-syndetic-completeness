import QuotaTrack

/-! Eventual exclusion of each distance suffices for the converse. -/
namespace Erdos332.Quota
open Finset
open scoped Classical
set_option autoImplicit false

variable {e L : ℕ → ℕ} {T A : Set ℕ}

theorem cutoff (ha : avoids A T) (r : ℕ) :
    ∃ C : ℕ, ∀ x ∈ A, ∀ y ∈ A, C ≤ x → C ≤ y → x < y → y-x ≤ r → y-x ∉ T := by
  let W (d : ℕ) := witnesses A (d : ℤ)
  have f : ∀ d ∈ T ∩ Set.Iic r, (W d).Finite := by
    intro d hd
    by_contra hi
    exact ha d hd.1 hi
  obtain ⟨C,hC⟩ := ((((Set.finite_Iic r).subset
    (Set.inter_subset_right (s := T) (t := Set.Iic r))).biUnion f).image Prod.fst).bddAbove
  refine ⟨C+1,?_⟩
  intro x hx y hy _ hcy hlt hle ht
  have he : (y,x) ∈ W (y-x) := ⟨hy,hx,by dsimp; omega⟩
  have : y ≤ C := hC ⟨(y,x),Set.mem_biUnion (show y-x ∈ T ∩ Set.Iic r from ⟨ht,hle⟩) he,rfl⟩
  omega

theorem finite_test (he : StrictMono e) (hm : meets e L A) (ha : avoids A T) :
    fits e L T := by
  intro r k hk
  obtain ⟨C,hC⟩ := cutoff ha r
  obtain ⟨N,hN⟩ := hm (2*k) (by omega)
  refine ⟨N+C+2*k*C,fun n hn => ?_⟩
  let B := e ⁻¹' A
  let I := (Ico C n).filter (· ∈ B)
  refine ⟨I,fun i hi => mem_range.mpr (mem_Ico.mp (mem_filter.mp hi).1).2,?_,?_⟩
  · intro i hi j hj hij hle
    have hu (x : ℕ) (hx : x ∈ I) : C ≤ e x :=
      le_trans (mem_Ico.mp (mem_filter.mp hx).1).1 (he.id_le x)
    exact hC _ (mem_filter.mp hi).2 _ (mem_filter.mp hj).2
      (hu i hi) (hu j hj) (he hij) hle
  have h0 := hN n (by omega)
  have hx : hits B C ≤ C := (card_filter_le _ _).trans (card_range _).le
  have h1 : hits B n ≤ I.card+C := by
    rw [hits_split B (show C ≤ n by omega)]
    exact le_trans (Nat.add_le_add_right hx _) (Nat.add_comm C I.card).le
  exact shrink le_rfl h0 h1 (by omega)

theorem profile (he : StrictMono e) (hp : positive T) :
    fits e L T ↔ ∃ A : Set ℕ, A ⊆ Set.range e ∧ meets e L A ∧ avoids A T := by
  refine ⟨realize he hp,?_⟩
  rintro ⟨A,_,hm,ha⟩
  exact finite_test he hm ha

theorem symmetry (A : Set ℕ) {d : ℤ} (h : d ∈ D_A A) : -d ∈ D_A A := by
  apply (mem_iff _ _).mpr
  intro N
  obtain ⟨x,y,hx,hy,hX,hY,hd⟩ := (mem_iff _ _).mp h N
  exact ⟨y,x,hy,hx,hY,hX,by omega⟩

theorem width_zero {A : Set ℕ} {d : ℤ} (hd : d ∈ D_A A) : (0 : ℤ) ∈ D_A A := by
  apply (mem_iff _ _).mpr
  intro N
  obtain ⟨x,_,hx,_,hX,_,_⟩ := (mem_iff _ _).mp hd N
  exact ⟨x,x,hx,hx,hX,hX,by omega⟩

def exactWidth (A : Set ℕ) (m : ℕ) : Prop :=
  ∀ z : ℤ, ∃ d ∈ D_A A, z ≤ d ∧ d < z+(m : ℤ)

theorem unsigned {m : ℕ} (hm : 0 < m) :
    exactWidth A m ↔ ∀ z : ℕ, 0 < z →
      ∃ d : ℕ, (d : ℤ) ∈ D_A A ∧ z ≤ d ∧ d < z+m := by
  constructor
  · intro h z hz
    obtain ⟨d,hd,hl,hr⟩ := h (z : ℤ)
    exact ⟨d.toNat,by rwa [show (d.toNat : ℤ) = d by omega],by omega,by omega⟩
  intro h z
  by_cases p : 0 < z
  · obtain ⟨d,hd,hl,hr⟩ := h z.toNat (by omega)
    exact ⟨d,hd,by omega,by omega⟩
  by_cases q : z + (m : ℤ) ≤ 0
  · obtain ⟨d,hd,hl,hr⟩ := h (1-z-m).toNat (by omega)
    exact ⟨-d,symmetry _ hd,by omega,by omega⟩
  obtain ⟨_,hd,_,_⟩ := h 1 (by decide)
  exact ⟨0,width_zero hd,by omega,by omega⟩

end Erdos332.Quota

import QuotaReduction

/-! No absolute locations have to be prescribed. Translate each prefix
independently and permit a single bounded tolerance at every sample site. -/
namespace Erdos332.Quota
open Finset
open scoped Classical
set_option autoImplicit false

def near (A : Set ℕ) (b : ℕ) : Set ℕ :=
  {u | ∃ x ∈ A, u ≤ x ∧ x ≤ u+b}

def moved (e L : ℕ → ℕ) (A : Set ℕ) : Prop :=
  ∀ k : ℕ, 0 < k → ∃ N, ∀ n ≥ N, ∃ t : ℕ,
    k * L n ≤ k * hits {i | e i + t ∈ A} n + n

def flexible (e L : ℕ → ℕ) (A : Set ℕ) : Prop := ∃ b, moved e L (near A b)

def mobileMajority (e : ℕ → ℕ) (A : Set ℕ) : Prop :=
  ∃ b p : ℕ, 0 < p ∧ ∃ N, ∀ n ≥ N, ∃ t : ℕ,
    (p+1)*n ≤ p*(2*hits {i | e i + t ∈ near A b} n)

variable {e L : ℕ → ℕ} {T A : Set ℕ} {m b : ℕ}

theorem exact_zero (e : ℕ → ℕ) (A : Set ℕ) :
    {i | e i + 0 ∈ near A 0} = e ⁻¹' A := by
  ext i
  simp only [Set.mem_ofPred_eq,Nat.add_zero,Set.mem_preimage,near]
  exact ⟨by rintro ⟨x,hx,h1,h2⟩; exact (le_antisymm h1 h2).symm ▸ hx,
    fun hi => ⟨e i,hi,le_rfl,le_rfl⟩⟩

theorem mobile_of_fixed (hm : meets e L A) : flexible e L A := by
  refine ⟨0,fun k hk => ?_⟩
  obtain ⟨N,hN⟩ := hm k hk
  exact ⟨N,fun n hn => ⟨0,by rw [exact_zero]; exact hN _ hn⟩⟩

theorem capacity_on_moves (he : StrictMono e) (hm : moved e L A) (ha : avoids A T) :
    fits e L T := by
  intro r k hk
  obtain ⟨C,hC⟩ := cutoff ha r
  obtain ⟨N,hN⟩ := hm (2*k) (by omega)
  refine ⟨N+C+2*k*C,fun n hn => ?_⟩
  obtain ⟨t,h0⟩ := hN n (by omega)
  let B := {i | e i + t ∈ A}
  let I := (Ico C n).filter (· ∈ B)
  refine ⟨I,fun i hi => mem_range.mpr (mem_Ico.mp (mem_filter.mp hi).1).2,?_,?_⟩
  · intro i hi j hj hij hle hT
    have hu (x : ℕ) (hx : x ∈ I) : C ≤ e x+t :=
      le_trans (le_trans (mem_Ico.mp (mem_filter.mp hx).1).1
        (show x ≤ e x from he.id_le _)) (Nat.le_add_right _ _)
    have hlt := he hij
    exact hC (e i+t) (mem_filter.mp hi).2 (e j+t) (mem_filter.mp hj).2
      (hu i hi) (hu j hj) (by omega) (by omega) (by rwa [Nat.add_sub_add_right])
  have hx : hits B C ≤ C := (card_filter_le _ _).trans (card_range _).le
  have h1 : hits B n ≤ I.card+C := by
    rw [hits_split B (show C ≤ n by omega)]
    exact le_trans (Nat.add_le_add_right hx _) (Nat.add_comm C I.card).le
  exact shrink le_rfl h0 h1 (by omega)

theorem to_width (h : exactWidth (near A b) m) :
    exactWidth A (m+2*b) := by
  intro z
  by_contra hn
  let T := Set.Ico z (z+(↑(m+2*b) : ℤ))
  have small : ∀ d ∈ T, (witnesses A d).Finite := by
    intro d hd
    by_contra hi
    exact hn ⟨d,hi,hd.1,hd.2⟩
  obtain ⟨C,hC⟩ := (((Set.finite_Ico z (z+(↑(m+2*b) : ℤ))).biUnion small).image Prod.fst).bddAbove
  obtain ⟨d,hd,hl,hr⟩ := h (z+b)
  obtain ⟨x,y,⟨u,hu,hx1,hx2⟩,⟨v,hv,hy1,hy2⟩,hc,_,he⟩ := (mem_iff _ _).mp hd (C+1)
  have ht : (u : ℤ)-v ∈ T := ⟨by omega,by omega⟩
  have : u ≤ C := hC ⟨(u,v),Set.mem_biUnion ht (show (u,v) ∈ witnesses A ((u : ℤ)-v)
    from ⟨hu,hv,rfl⟩),rfl⟩
  omega

theorem promoted (h : HasBoundedGaps (D_A (near A b))) :
    HasBoundedGaps (D_A A) := by
  obtain ⟨m,hm,hw⟩ := h
  exact ⟨m+2*b,by omega,to_width hw⟩

theorem moving_sufficient (he : StrictMono e) (hp : passes e L) (hm : moved e L A) :
    HasBoundedGaps (D_A A) := by
  by_contra hn
  obtain ⟨T,ht,hk,ha⟩ := (obstruction A).mp hn
  exact hp T ht hk (capacity_on_moves he hm ha)

theorem moving_classification (he : StrictMono e) (L : ℕ → ℕ) :
    passes e L ↔ ∀ A, flexible e L A → HasBoundedGaps (D_A A) := by
  refine ⟨?_,fun h => (classification he L).mpr (fun A ha => h A (mobile_of_fixed ha))⟩
  rintro h A ⟨b,hb⟩
  exact promoted (moving_sufficient he h hb)

end Erdos332.Quota

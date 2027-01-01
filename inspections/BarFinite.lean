import BarLength

namespace Erdos332.Quota.Law.Fixed.Inspection
set_option autoImplicit false

/-! One explicit test, with no machine index or recursion-theoretic
parameter. Test all pairs 1 ≤ r, allowance r ≤ R on the prefix [0,horizon R).
Each strip has first endpoints in the input. Every m consecutive
pairs together must have at least m+1 of their 2m sites in the input. -/

def spanTime (r : ℕ) := (2*r)^2
def allowance (r : ℕ) := spanTime r * (spanTime r + 1)
def horizon (R : ℕ) := anchor (spanTime R)

def rowOK (A : Set ℕ) (N r : ℕ) (x : ℕ → ℕ) :=
  (∀ i < r, r ≤ x i ∧ x i + (i+1) < N ∧ x i ∈ A) ∧
  ∀ i j, i < j → j < r → x i + (i+1) < x j

def stripe (A : Set ℕ) (N r m : ℕ) :=
  ∃ x, rowOK A N r x ∧ ∀ z, z+m ≤ r →
    ∃ i ≥ z, i < z+m ∧ x i+(i+1) ∈ A

def simple (A : Set ℕ) :=
  ∀ r : ℕ, 0 < r → ∀ R ≥ allowance r,
    stripe A (horizon R) r 1 ∨ stripe A (horizon R) R (allowance r)

theorem span_ge (r : ℕ) : r ≤ spanTime r := by
  unfold spanTime
  nlinarith [Nat.zero_le (r*r)]

theorem allot (r : ℕ) : spanTime r ≤ allowance r :=
  Nat.le_mul_of_pos_right _ (Nat.succ_pos _)

theorem stripe_more {A B : Set ℕ} (h : A ⊆ B) {N r m : ℕ}
    (hs : stripe A N r m) : stripe B N r m := by
  obtain ⟨x,⟨hx,hy⟩,hz⟩ := hs
  refine ⟨x,⟨fun i hi => ?_,hy⟩,fun s hs => ?_⟩
  · obtain ⟨h1,h2,h3⟩ := hx i hi
    exact ⟨h1,h2,h h3⟩
  obtain ⟨i,hi,hu,hh⟩ := hz s hs
  exact ⟨i,hi,hu,h hh⟩

theorem simple_more {A B : Set ℕ} (h : A ⊆ B) (ha : simple A) : simple B :=
  fun r hr R hR => (ha r hr R hR).imp (stripe_more h) (stripe_more h)

theorem frequent_stripe {A : Set ℕ} {m : ℕ} (hm : 0 < m)
    (h : ∀ k, ∃ r ≥ k, ∃ N, stripe A N r m) : exactWidth A m := by
  by_contra hn
  rw [unsigned hm] at hn
  push Not at hn
  obtain ⟨z,hz,hh⟩ := hn
  have hh' : avoids A (Set.Ico z (z+m)) :=
    fun d hd hD => (not_lt_of_ge (hh d hD hd.1)) hd.2
  obtain ⟨C,hC⟩ := cutoff hh' (z+m)
  obtain ⟨r,hr,N,x,hx,hu⟩ := h (C+z+m)
  obtain ⟨i,hi,hi',he⟩ := hu (z-1) (by omega)
  obtain ⟨hl,_,ha⟩ := hx.1 i (by omega)
  exact hC _ ha _ he (by omega) (by omega) (by omega) (by omega) ⟨by omega,by omega⟩

theorem numerical (A : Set ℕ) (h : simple A) :
    exactWidth A 1 ∨ ∃ r, 0 < r ∧
      (∀ R ≥ allowance r, ¬stripe A (horizon R) r 1) ∧ exactWidth A (allowance r) := by
  by_cases hf : ∀ r : ℕ, 0 < r → ∃ R ≥ allowance r, stripe A (horizon R) r 1
  · left
    apply frequent_stripe (by decide)
    intro k
    obtain ⟨R,_,h'⟩ := hf (k+1) (by omega)
    exact ⟨_,Nat.le_succ _,_,h'⟩
  push Not at hf
  obtain ⟨r,hr,hu⟩ := hf
  right
  refine ⟨r,hr,hu,frequent_stripe (lt_of_lt_of_le hr ((span_ge r).trans (allot r))) ?_⟩
  intro k
  let R := k + allowance r
  have hR : allowance r ≤ R := Nat.le_add_left _ _
  exact ⟨R,Nat.le_add_right _ _,_,(h r hr R hR).resolve_left (hu R hR)⟩

theorem elementary (A : Set ℕ) (h : simple A) : HasBoundedGaps (D_A A) := by
  rcases numerical A h with hw|⟨r,hr,_,hw⟩
  · exact ⟨1,by decide,hw⟩
  exact ⟨_,lt_of_lt_of_le hr ((span_ge r).trans (allot r)),hw⟩

end Erdos332.Quota.Law.Fixed.Inspection

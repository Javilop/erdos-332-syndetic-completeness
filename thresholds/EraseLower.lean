import ErasePull

/-! No increasing list can improve on the reciprocal of the recurrent clique rank. -/
namespace Erdos332.Quota.Erase
open Finset
open scoped Classical
set_option autoImplicit false

/-- Strict lower density above p/q, expressed entirely in natural numbers.
The positive integer c certifies a uniform margin of at least 1/(c*q). -/
def above (e : ℕ → ℕ) (p q : ℕ) (A : Set ℕ) : Prop :=
  ∃ c : ℕ, 0 < c ∧ ∃ N, ∀ n ≥ N, (c*p+1)*n ≤ (c*q)*hits (e ⁻¹' A) n

def sound (e : ℕ → ℕ) (p q : ℕ) : Prop :=
  ∀ A : Set ℕ, above e p q A → HasBoundedGaps (D_A A)

def attainable (A : Set ℕ) (p q : ℕ) : Prop :=
  ∃ e, StrictMono e ∧ Set.range e ⊆ A ∧ sound e p q

def threshold (A : Set ℕ) (p q : ℕ) : Prop :=
  ∀ k : ℕ, k*p < q → rankAtLeast A (k+1)

variable {T A X : Set ℕ} {e : ℕ → ℕ} {p q k c : ℕ}

theorem round_down (hc : 0 < c) (hq : 0 < q)
    (hm : meets e (rate (c*p+3) (c*q)) X) : above e p q X := by
  obtain ⟨N,h⟩ := hm (c*q) (Nat.mul_pos hc hq)
  refine ⟨c,hc,N+c*q,fun n hn => ?_⟩
  have hh := h n (by omega)
  have hl := Nat.lt_mul_div_succ ((c*p+3)*n) (Nat.mul_pos hc hq)
  unfold rate at hh
  rw [Nat.mul_add (c*q),Nat.mul_one] at hl
  rw [Nat.add_mul (c*p) 3] at hl hh
  rw [Nat.add_mul (c*p) 1]
  omega

theorem bad_input (he : StrictMono e) (ha : Set.range e ⊆ A)
    (ht : thick T) (hn : ¬rich A T (k+1)) (hk : 0 < k) (hp : k*p < q) :
    ∃ X : Set ℕ, X ⊆ Set.range e ∧ above e p q X ∧ ¬HasBoundedGaps (D_A X) := by
  let c := 3*k+1
  have hc : 0 < c := Nat.succ_pos _
  have hq : 0 < q := by omega
  have h : (c*p+3)*k < c*q := by
    have hu := Nat.mul_le_mul_left c (show k*p+1 ≤ q from hp)
    have hh : 3*k < c := Nat.lt_succ_self _
    nlinarith only [hu,hh]
  obtain ⟨B,hb⟩ := tower_exists ht (Nat.mul_pos hc hq)
  obtain ⟨Y,hy,hm,hu⟩ := realize he (thin_positive hb) (fit_below he ha hn hk h hb)
  exact ⟨Y,hy,round_down hc hq hm,(obstruction Y).mpr
    ⟨thin B,thin_positive hb,thin_thick B,hu⟩⟩

theorem necessary (h : attainable A p q) : threshold A p q := by
  obtain ⟨e,he,ha,hs⟩ := h
  intro k hp T _ ht
  by_cases hk : k = 0
  · subst k
    refine ⟨0,fun u => ⟨{e u},?_,by simp [clique],by simp⟩⟩
    intro x hx
    rw [mem_singleton.mp hx]
    exact ⟨ha ⟨_,rfl⟩,he.id_le _⟩
  by_contra hn
  obtain ⟨X,_,hx,hbad⟩ := bad_input he ha ht hn (by omega) hp
  exact hbad (hs X hx)

end Erdos332.Quota.Erase

import EraseUniform

/-! The same optimum allows each prefix its own shift and any fixed tolerance. -/
namespace Erdos332.Quota.Erase
open Finset
open scoped Classical
set_option autoImplicit false

def movingAbove (e : ℕ → ℕ) (p q : ℕ) (X : Set ℕ) : Prop :=
  ∃ b c : ℕ, 0 < c ∧ ∃ N, ∀ n ≥ N, ∃ t : ℕ,
    (c*p+1)*n ≤ (c*q)*hits {i | e i + t ∈ near X b} n

variable {e : ℕ → ℕ} {A X : Set ℕ} {p q : ℕ}

theorem movable_above (h : above e p q X) : movingAbove e p q X := by
  obtain ⟨c,hc,N,hN⟩ := h
  exact ⟨0,c,hc,N,fun n hn => ⟨0,by rw [exact_zero];exact hN n hn⟩⟩

theorem mobile_exact (he : StrictMono e) (hq : 0 < q) :
    sound e p q ↔ ∀ X, movingAbove e p q X → HasBoundedGaps (D_A X) := by
  refine ⟨?_,fun h Y hy => h _ (movable_above hy)⟩
  rintro h Y ⟨b,c,hc,N,hN⟩
  have hp : passes e (rate (3*c*p+3) (3*c*q)) :=
    (classification he _).mpr (fun B hm => h B (round_down (by omega : 0 < 3*c) hq hm))
  apply (moving_classification he _).mp hp
  refine ⟨b,fun j _ => ⟨N,fun n hn => ?_⟩⟩
  obtain ⟨t,ht⟩ := hN n hn
  have h1 : rate (3*c*p+3) (3*c*q) n ≤ hits {i | e i + t ∈ near Y b} n := by
    apply Nat.div_le_of_le_mul
    nlinarith only [ht]
  exact ⟨t,le_trans (Nat.mul_le_mul_left j h1) (Nat.le_add_right _ _)⟩

theorem mobile_optimal (ha : cofinal A) (g : ℕ → ℕ) (p : ℕ) (hq : 0 < q) :
    (∀ X, movingAbove (sample g A) p q X → HasBoundedGaps (D_A X)) ↔ threshold A p q :=
  ((mobile_exact (sample_mono ha g) hq).symm.trans (simultaneous ha g p hq)).trans
    (exact_threshold A p hq)

/-- The input X occurs only in a test on individual sampled sites.
Rank is a property of the reference set R. -/
def erdos_332.answer (X : Set ℕ) : Prop :=
  ∃ R : Set ℕ, ∃ k : ℕ, 2 ≤ k ∧ rankAtLeast R k ∧ movingAbove (sample (fun _ => 0) R) 1 k X

theorem erdos_332 (A : Set ℕ) : erdos_332.answer A → HasBoundedGaps (D_A A) := by
  rintro ⟨R,k,hk,hr,ha⟩
  have hc := has_sites (smaller_rank hr (show 1 ≤ k by omega))
  have hi := (at_one_over R (by omega : 0 < k)).mpr hr
  exact (mobile_optimal hc _ 1 (by omega : 0 < k)).mpr (necessary hi) A ha

theorem exact_answer (A : Set ℕ) : erdos_332.answer A ↔ HasBoundedGaps (D_A A) := by
  refine ⟨erdos_332 A,fun h => ?_⟩
  have hr := rank_two h
  exact ⟨A,2,le_rfl,hr,movable_above (full_rate (sample_inside (has_sites hr) _))⟩

end Erdos332.Quota.Erase

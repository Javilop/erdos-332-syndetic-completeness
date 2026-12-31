import QuotaMove

/-! Promotion of a fixed-position majority theorem to free translations. -/
namespace Erdos332.Quota
set_option autoImplicit false

theorem mobile_of_majority {e : ℕ → ℕ} {A : Set ℕ} (hm : majority e A) :
    mobileMajority e A := by
  obtain ⟨p,hp,N,h⟩ := hm
  exact ⟨0,p,hp,N,fun n hn => ⟨0,by rw [exact_zero]; exact h _ hn⟩⟩

theorem majority_transfer {e : ℕ → ℕ} (he : StrictMono e) :
    (∀ A, majority e A → HasBoundedGaps (D_A A)) ↔
      ∀ A, mobileMajority e A → HasBoundedGaps (D_A A) := by
  refine ⟨?_,fun h A hm => h A (mobile_of_majority hm)⟩
  rintro h A ⟨b,p,hp,N,hN⟩
  have hc : passes e (quota p) :=
    (classification he _).mpr (fun B hm => h B ((quota_iff e B).mpr ⟨p,hp,hm⟩))
  apply (moving_classification he _).mp hc
  refine ⟨b,fun k _ => ⟨N,?_⟩⟩
  intro n hn
  obtain ⟨t,ht⟩ := hN n hn
  exact ⟨t,le_trans (Nat.mul_le_mul_left k (quota_bound (p := p) ht)) (Nat.le_add_right _ _)⟩

theorem flexible_rule {e : ℕ → ℕ} {G : Graph} (he : emitter e G) :
    controls G ↔ ∀ A, mobileMajority e A → HasBoundedGaps (D_A A) :=
  (graph_criterion he).trans (majority_transfer he.inc)

theorem one_sampler (g : ℕ → ℕ) :
    ∃ e, emitter e palette ∧ (∀ i, g i ≤ e i) ∧
      (∀ A, mobileMajority e A → HasBoundedGaps (D_A A)) ∧
      ∀ n : ℕ, ∃ A, A ⊆ Set.range e ∧ majority e A ∧
        (∀ j, hits (e ⁻¹' A) (4*j) = 3*j) ∧ leastAt A (n+1) := by
  obtain ⟨e,he,hg,hm,hw⟩ := palette_example g
  exact ⟨e,he,hg,(majority_transfer he.inc).mp hm,hw⟩

theorem flexible_reduction (G : Graph) (g : ℕ → ℕ) :
    ∃ e, emitter e (code G) ∧ (∀ i, g i ≤ e i) ∧
      ((∀ A, mobileMajority e A → HasBoundedGaps (D_A A)) ↔ ¬clique G) ∧
      ((∀ A, flexible e (quota 2) A → HasBoundedGaps (D_A A)) ↔ ¬clique G) := by
  obtain ⟨e,he,hg,hm,hw⟩ := reduction G g
  exact ⟨e,he,hg,(majority_transfer he.inc).symm.trans hm,
    (moving_classification he.inc _).symm.trans ((classification he.inc _).trans hw)⟩

def movable (A : Set ℕ) :=
  ∃ (e L : ℕ → ℕ), StrictMono e ∧ passes e L ∧ flexible e L A

theorem all_inputs (A : Set ℕ) : movable A ↔ HasBoundedGaps (D_A A) := by
  constructor
  · rintro ⟨e,L,he,hp,ha⟩
    exact (moving_classification he L).mp hp A ha
  intro h
  obtain ⟨e,L,he,hp,ha⟩ := (exhaustive A).mpr h
  exact ⟨e,L,he,hp,mobile_of_fixed ha⟩

end Erdos332.Quota

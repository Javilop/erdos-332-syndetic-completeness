import QuotaFinite

/-! Characterize entire sufficient hypotheses, not just individual sets. -/
namespace Erdos332.Quota
set_option autoImplicit false

variable {e L : ℕ → ℕ} {T A : Set ℕ}

theorem obstruction (A : Set ℕ) :
    ¬HasBoundedGaps (D_A A) ↔ ∃ T : Set ℕ, positive T ∧ thick T ∧ avoids A T := by
  constructor
  · intro hn
    refine ⟨{d : ℕ | 0 < d ∧ (d : ℤ) ∉ D_A A},fun _ h => h.1,?_,fun _ h => h.2⟩
    intro m hm
    have hu : ¬exactWidth A m := fun h => hn ⟨m,hm,h⟩
    rw [unsigned hm] at hu
    push Not at hu
    obtain ⟨z,hz,h⟩ := hu
    refine ⟨z,hz,fun d hd he => ⟨by omega,?_⟩⟩
    intro hd'
    exact (not_le_of_gt he) (h d hd' hd)
  rintro ⟨T,_,ht,ha⟩ ⟨m,hm,hw⟩
  obtain ⟨z,hz,h⟩ := ht m hm
  obtain ⟨d,hd,hl,hr⟩ := (unsigned hm).mp hw z hz
  exact ha d (h _ hl hr) hd

theorem sufficient (he : StrictMono e) (hp : passes e L) (hm : meets e L A) :
    HasBoundedGaps (D_A A) := by
  by_contra hn
  obtain ⟨T,ht,hk,ha⟩ := (obstruction A).mp hn
  exact hp T ht hk (finite_test he hm ha)

theorem classification (he : StrictMono e) (L : ℕ → ℕ) :
    passes e L ↔ ∀ A : Set ℕ, meets e L A → HasBoundedGaps (D_A A) := by
  refine ⟨fun hp _ hm => sufficient he hp hm,?_⟩
  intro h T ht hk hf
  obtain ⟨A,_,hm,ha⟩ := realize he ht hf
  exact (obstruction A).mpr ⟨T,ht,hk,ha⟩ (h A hm)

def passesAt (e L : ℕ → ℕ) (m : ℕ) : Prop :=
  ∀ z : ℕ, 0 < z → ¬fits e L (Set.Ico z (z+m))

theorem fixed_classification (he : StrictMono e) (L : ℕ → ℕ) {m : ℕ} (hm : 0 < m) :
    passesAt e L m ↔ ∀ A : Set ℕ, meets e L A → exactWidth A m := by
  constructor
  · intro h A hA
    apply (unsigned hm).mpr
    intro z hz
    by_contra hn
    apply h z hz
    apply finite_test he hA
    intro d hd hD
    exact hn ⟨d,hD,hd.1,hd.2⟩
  intro h z hz hf
  have hp : positive (Set.Ico z (z+m)) :=
    fun _ hd => lt_of_lt_of_le hz hd.1
  obtain ⟨A,_,hA,ha⟩ := realize he hp hf
  obtain ⟨d,hd,hl,hr⟩ := (unsigned hm).mp (h A hA) z hz
  exact ha d ⟨hl,hr⟩ hd

end Erdos332.Quota

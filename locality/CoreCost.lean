import CoreEscape

/-! Optimal sample size even with a separate spacing cutoff for every input. -/
namespace Erdos332.Probe
open Set Erdos332.Patch
open scoped Classical
noncomputable section
set_option autoImplicit false

theorem zero_far (F : Set ℕ) : spaced 0 F := fun _ h => h.1

theorem shared_rule {M : ℕ} (P : ℕ → Set (Set ℕ)) (hf : ∀ i, finiteTests (P i))
    (hs : ∀ i, sound (P i)) (h : individually M P) :
    ∃ i R, sound (farPart (P i) R) ∧
      (∀ A, bound M A → two A (farPart (P i) R)) ∧
      (∀ F ∈ farPart (P i) R, run M (distances F)) ∧
      (∀ B, ∃ F ∈ farPart (P i) (R+B), 2*M ≤ F.ncard) := by
  obtain ⟨i,R,hi⟩ := one_tail P (fun i F hF => (hf i F hF).1) h
  have safe := sound_far (hf i) (hs i) R
  refine ⟨i,R,safe,fun _ hb F hF => has_hit hb (hi F hF),hi,?_⟩
  intro B
  obtain ⟨_,hd⟩ := (exactly _ (finite_far (hf i) R)).mp safe _ (wide M (R+B))
  obtain ⟨F,hF,_,_,_,_,_,_,_,_,ht⟩ := hd 0
  exact ⟨F,⟨hF.1,fun e he => lt_of_le_of_lt (by omega : R+B ≤ R+B+M) (above (length_in ht he))⟩,
    costly (hf i F hF.1).1 ht (hi F hF)⟩

theorem stringent (M K : ℕ) (hm : 0 < M) :
    (∃ P : ℕ → Set (Set ℕ),
      (∀ i, ∀ F ∈ P i, F.Finite ∧ 2 ≤ F.ncard ∧ F.ncard ≤ K) ∧
      (∀ i, sound (P i)) ∧ individually M P) ↔ 2*M ≤ K := by
  constructor
  · rintro ⟨P,hf,hs,hh⟩
    obtain ⟨i,hi⟩ := high_cost
      (fun i F hf' => ⟨(hf i F hf').1,(hf i F hf').2.1⟩) hs hh
    obtain ⟨F,hF,hc⟩ := hi 0
    exact hc.trans (hf i F hF.1).2.2
  intro hk
  refine ⟨fun _ => digitTests M,?_,fun _ => digit_succeeds hm,?_⟩
  · intro _ F he
    have hu := digit_finite hm F he
    exact ⟨hu.1,hu.2,he.1.2.1.trans hk⟩
  · intro A h
    exact ⟨0,0,fun F hF => digit_accepts _ h.2.1 F hF.1⟩

/-- This particular sound rule reaches the sharp cutoff, using just those
samples in the catalogue which are individually unavoidable on the class. -/
theorem sharp_rule (M : ℕ) (hm : 0 < M) (A : Set ℕ) :
    two A (digitTests M) ↔
      ∀ F : Set ℕ, F.Finite → F ⊆ C → F.ncard ≤ 2*M →
        (∀ B, exactInput M B → hit B F) → hit A F := by
  constructor
  · intro h F hF hC hn hh
    exact h F ⟨⟨hF,hn,(mandatory hm hF).mp hh⟩,by rwa [← C_eq]⟩
  · rintro h F ⟨⟨hF,hn,hr⟩,hC⟩
    exact h F hF (by rwa [C_eq]) hn ((mandatory hm hF).mpr hr)

end
end Erdos332.Probe

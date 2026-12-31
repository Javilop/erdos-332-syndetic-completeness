import ProbeBands

/-! A uniform tail bound for a forbidden distance, independent of all other omissions. -/
namespace Erdos332.Probe
open Set Erdos332.Patch
open scoped Classical
noncomputable section
set_option autoImplicit false

def thin (T : Set ℕ) := islands T (fun _ => 0)

theorem thin_zero (T : Set ℕ) : BanachZero (thin T) := islands_zero _ _

theorem uniform :
    ∃ b : ℕ → ℕ, ∀ T : Set ℕ, ∀ d ∈ T, 0 < d →
      ∀ a ∈ thin T, a+d ∈ thin T → a ≤ b d := by
  choose c hc using fun d : ℕ => cutoffs (thin {d})
  refine ⟨fun d => c d d,?_⟩
  intro T d hd hp a ha ha'
  have sub : thin T ⊆ thin {d} := by
    rintro x ⟨i,⟨he,h1,h2⟩,hx⟩
    refine ⟨i,⟨he,h1,?_⟩,hx⟩
    intro ht
    apply h2
    rw [mem_singleton_iff] at ht
    rwa [ht]
  exact hc d d (avoids _ hp (mem_singleton d)) _ (sub ha) (sub ha')

theorem recovers {T : Set ℕ} {d : ℕ} (h : 0 < d) (hd : d ∉ T) :
    (d:ℤ) ∈ D_A (thin T) := by
  apply (mem_iff _ _).mpr
  intro N
  obtain ⟨a,ha,h1,h2⟩ := put_pair (fun _ => 0) h
    (show d ∈ T → N ≤ 0 from fun ht => (hd ht).elim)
  exact ⟨_,_,h2,h1,by omega,ha,by omega⟩

theorem no_run_bound {M : ℕ} {T : Set ℕ} (ht : ¬run M T) :
    bound M (thin T) := by
  have pos (d : ℕ) (hd : 0 < d) :
      ∃ s ∈ D_A (thin T), (d:ℤ) ≤ s ∧ s < (d:ℤ)+M := by
    have h : ¬∀ i < M, d+i ∈ T := fun h => ht ⟨d,hd,h⟩
    obtain ⟨i,hi⟩ := not_forall.mp h
    have h' := not_imp.mp hi
    exact ⟨_,recovers (by omega) h'.2,by omega,by omega⟩
  intro z
  by_cases hz : 0 < z
  · obtain ⟨s,hs,h1,h2⟩ := pos z.toNat (by omega)
    exact ⟨_,hs,by omega,by omega⟩
  by_cases hh : 0 < z+M
  · obtain ⟨s,hs,_⟩ := pos 1 (by decide)
    exact ⟨0,zero_mem hs,by omega,hh⟩
  obtain ⟨s,hs,h1,h2⟩ := pos (1-z-M).toNat (by omega)
  exact ⟨-s,Patch.flip _ _ hs,by omega,by omega⟩

theorem least {M : ℕ} {T : Set ℕ} (ht : ∀ i : ℕ, 0 < i → i < M → i ∈ T)
    {k : ℕ} (hk : k < M) : ¬bound k (thin T) := by
  intro h
  obtain ⟨s,hs,h1,h2⟩ := h 1
  apply avoids (fun _ => 0) (by omega : 0 < s.toNat) (ht s.toNat (by omega) (by omega))
  rwa [show (s.toNat:ℤ)=s by omega]

end
end Erdos332.Probe

import SelectForce

/-! No quantified choice of a list in the answer. The algorithm is the
same on every input, including those for which the answer is negative. -/
namespace Erdos332.Quota.Select
set_option autoImplicit false

variable {g : ℕ → ℕ} {A B : Set ℕ} {m p : ℕ}

theorem infinite_of_gap (h : HasBoundedGaps (D_A A)) : A.Infinite := by
  obtain ⟨_,_,hw⟩ := h
  obtain ⟨d,hd,_⟩ := hw 0
  intro hf
  obtain ⟨u,hu⟩ := hf.bddAbove
  obtain ⟨x,_,hx,_,hh,_⟩ := (mem_iff _ _).mp hd (u+1)
  exact (not_lt_of_ge (hu hx)) hh

theorem quota_on_sample (g : ℕ → ℕ) (ha : A.Infinite) (hp : 0 < p) :
    meets (sample g A) (quota p) A := by
  intro k _
  refine ⟨0,fun n _ => ?_⟩
  have hall (i : ℕ) : i ∈ sample g A ⁻¹' A := sample_mem g ha ⟨i,rfl⟩
  have he : hits (sample g A ⁻¹' A) n = n := by simp [hits,hall]
  have hl : quota p n ≤ n := quota_bound (by nlinarith only [hp] : (p+1)*n ≤ p*(2*n))
  rw [he]
  exact (Nat.mul_le_mul_left k hl).trans (Nat.le_add_right _ _)

theorem exact_at (g : ℕ → ℕ) (ha : A.Infinite) (hp : 0 < p) (hm : 0 < m) :
    passesAt (sample g A) (quota p) m ↔ exactWidth A m := by
  rw [fixed_classification (sample_mono g A) _ hm]
  refine ⟨fun h => h A (quota_on_sample g ha hp),?_⟩
  intro hw B hb z
  obtain ⟨d,hd,hl,hr⟩ := hw z
  exact ⟨d,preserved hp (fixed_is_move hb) hd,hl,hr⟩

theorem exact_half (g : ℕ → ℕ) (ha : A.Infinite) (hm : 0 < m) :
    halfTest (sample g A) m ↔ exactWidth A m := by
  rw [cap_equivalence (sample_mono g A) hm]
  refine ⟨fun h => h A (full_majority (sample_mem g ha)),?_⟩
  intro hw B hb z
  obtain ⟨d,hd,hl,hr⟩ := hw z
  exact ⟨d,preserved_fixed hb hd,hl,hr⟩

theorem exact_rule (g : ℕ → ℕ) (ha : A.Infinite) (hp : 0 < p) :
    passes (sample g A) (quota p) ↔ HasBoundedGaps (D_A A) := by
  rw [classification (sample_mono g A)]
  refine ⟨fun h => h A (quota_on_sample g ha hp),?_⟩
  rintro ⟨m,hm,hw⟩ B hb
  exact ⟨m,hm,(fixed_classification (sample_mono g A) _ hm).mp
    ((exact_at g ha hp hm).mpr hw) B hb⟩

theorem exact_for_goals {ι : Type*} (G : ι → ℕ → ℕ) (A : ι → Set ℕ)
    (hA : ∀ i, (A i).Infinite) (P : ι → ℕ) (hP : ∀ i, 0 < P i)
    (Q : (ι → Set ℕ) → Prop) (hQ : Monotone Q) :
    goalTest (fun i => sample (G i) (A i)) (fun i => quota (P i)) Q ↔
      Q (fun i => recurrent (A i)) := by
  rw [all_moves _ _ (fun i => sample_mono (G i) (A i)) _ hQ]
  refine ⟨fun h => h A (fun i => fixed_is_move (quota_on_sample (G i) (hA i) (hP i))),?_⟩
  exact fun h B hb => hQ (show (fun i => recurrent (A i)) ≤ (fun i => recurrent (B i))
    from fun i => pos_preserved (hP i) (hb i)) h

def erdos_332.answer (A : Set ℕ) : Prop :=
  A.Infinite ∧ passes (sample (fun _ => 0) A) (quota 2)

theorem erdos_332 (A : Set ℕ) : erdos_332.answer A → HasBoundedGaps (D_A A) := by
  rintro ⟨ha,h⟩
  exact (exact_rule _ ha (by decide : 0 < 2)).mp h

theorem uniform_answer (A : Set ℕ) : erdos_332.answer A ↔ HasBoundedGaps (D_A A) := by
  refine ⟨erdos_332 A,fun h => ?_⟩
  have ha := infinite_of_gap h
  exact ⟨ha,(exact_rule _ ha (by decide : 0 < 2)).mpr h⟩

end Erdos332.Quota.Select

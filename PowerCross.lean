import PowerInterface

/-! The two cross-branch hypotheses determine the whole recurring-difference
set. The proof uses the growth of each separate branch and finite pigeonhole
on the possible labels. The index bound on the labels is unnecessary here. -/

namespace Erdos332.Power

open Set
set_option autoImplicit false

theorem coarse_growth {k : ℕ} (hk : 2 ≤ k) {β : ℝ} (hb : 1 ≤ β)
    {m n : ℕ} (hmn : m < n) :
    ⌊(β*m)^k⌋₊ + m ≤ ⌊(β*n)^k⌋₊ := by
  have hb₀ : 0 ≤ β := by linarith
  have h₀ : 0 ≤ β * (m:ℝ) := by positivity
  have hm : (m:ℝ) ≤ β*m := by nlinarith
  have h₁ : β * (m:ℝ) + 1 ≤ β*n := by
    have : (m:ℝ)+1 ≤ (n:ℝ) := by exact_mod_cast hmn
    nlinarith
  have h₂ : (β*m)^(k-1) ≤ (β*n)^(k-1) :=
    pow_le_pow_left₀ h₀ (by linarith) _
  have h₃ : (m:ℝ) ≤ (β*n)^(k-1) :=
    le_trans (by linarith : (m:ℝ) ≤ β*n) (le_self_pow₀ (by linarith) (by omega))
  rw [← Nat.floor_add_natCast (pow_nonneg h₀ k) m]
  apply Nat.floor_mono
  have he (r : ℝ) : r ^ k = r ^ (k-1) * r := by
    rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ k)]
  rw [he (β*m),he (β*n)]
  calc
    _ ≤ (β*n)^(k-1)*(β*m) + (β*n)^(k-1) :=
      add_le_add (mul_le_mul_of_nonneg_right h₂ h₀) h₃
    _ = (β*n)^(k-1)*(β*m+1) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h₁ (by positivity)

theorem plain_growth {k : ℕ} (hk : 2 ≤ k) {m n : ℕ} (hmn : m < n) :
    m^k + m ≤ n^k := by
  simpa only [one_mul,← Nat.cast_pow,Nat.floor_natCast] using
    (coarse_growth hk (by norm_num : (1:ℝ) ≤ 1) hmn)

private theorem late_cross {f g : ℕ → ℕ}
    (hf : ∀ {i j : ℕ}, i < j → f i + i ≤ f j)
    (hg : ∀ {i j : ℕ}, i < j → g i + i ≤ g j)
    {z : ℤ} (hz : z ∈ D_A (range f ∪ range g)) (hne : z ≠ 0) (N : ℕ) :
    ∃ m n, N ≤ m ∧ N ≤ n ∧ ((g n:ℤ) - f m).natAbs = z.natAbs := by
  let L := z.natAbs + N + 1
  let K := f L + g L + 1
  have hfl {m : ℕ} (h : K ≤ f m) : L ≤ m := by
    by_contra! h'
    have := hf h'
    unfold K at h
    omega
  have hgl {m : ℕ} (h : K ≤ g m) : L ≤ m := by
    by_contra! h'
    have := hg h'
    unfold K at h
    omega
  have exclude {p : ℕ → ℕ} (hp : ∀ {i j : ℕ}, i < j → p i + i ≤ p j)
      (hl : ∀ {i}, K ≤ p i → L ≤ i)
      {i j : ℕ} (hi : K ≤ p i) (hj : K ≤ p j) (he : (p i:ℤ) - p j = z) : False := by
    have hi' := hl hi
    have hj' := hl hj
    unfold L at hi' hj'
    rcases lt_trichotomy i j with h|h|h
    · have := hp h; omega
    · subst j; omega
    · have := hp h; omega
  obtain ⟨x,y,hx,hy,h₁,h₂,he⟩ := (mem_iff _ _).mp hz K
  rcases hx with ⟨i,rfl⟩|⟨i,rfl⟩ <;> rcases hy with ⟨j,rfl⟩|⟨j,rfl⟩
  · exact (exclude hf hfl h₁ h₂ he).elim
  · exact ⟨i,j,(show N ≤ L by unfold L; omega).trans (hfl h₁),
      (show N ≤ L by unfold L; omega).trans (hgl h₂),by omega⟩
  · exact ⟨j,i,(show N ≤ L by unfold L; omega).trans (hfl h₂),
      (show N ≤ L by unfold L; omega).trans (hgl h₁),by omega⟩
  · exact (exclude hg hgl h₁ h₂ he).elim

private theorem recurring_label {k B : ℕ} {d : ℕ → ℕ}
    (h : ∀ i, ∃ j ≥ i, ∃ t : ℕ, 1 ≤ t ∧ B = t^k * d j) :
    ∃ t a : ℕ, 1 ≤ t ∧ returns d a ∧ B = t^k * a := by
  by_contra hn
  have cutoff (a : ℕ) :
      ∃ I, ∀ j ≥ I, d j = a → ∀ t : ℕ, 1 ≤ t → B ≠ t^k*a := by
    by_cases hr : returns d a
    · exact ⟨0,fun _ _ _ t ht he => hn ⟨t,a,ht,hr,he⟩⟩
    obtain ⟨I,hI⟩ := not_forall.mp hr
    exact ⟨I,fun j hj he => (hI ⟨j,hj,he⟩).elim⟩
  choose L hL using cutoff
  obtain ⟨I,hI⟩ := ((finite_Iic B).image L).bddAbove
  obtain ⟨j,hj,t,ht,he⟩ := h I
  have ha : d j ≤ B := he.symm ▸ Nat.le_mul_of_pos_left (d j) (Nat.one_le_pow _ _ ht)
  have hc : L (d j) ≤ I := hI ⟨d j,ha,rfl⟩
  exact hL _ j (hc.trans hj) rfl t ht he

theorem sound_of_crossSpec {k : ℕ} {β : ℝ} {d : ℕ → ℕ}
    (hk : 2 ≤ k) (hb : 1 ≤ β) (hs : crossSpec k β d) : sound k β d := by
  unfold sound
  ext z
  constructor
  · intro hz
    by_cases h : z = 0
    · exact Or.inl h
    refine Or.inr (recurring_label (fun I => ?_))
    obtain ⟨N,hN⟩ := hs.2 z.natAbs I
    obtain ⟨m,n,hm,hn,he⟩ := late_cross
      (f := fun m => m^k) (g := fun n => ⌊(β*n)^k⌋₊)
      (plain_growth hk) (coarse_growth hk hb) hz h N
    obtain ⟨j,hj,t,ht,hf⟩ := hN m n hm hn he.le
    exact ⟨j,hj,t,ht,by omega⟩
  · rintro (rfl|⟨t,a,ht,hr,he⟩)
    · apply (mem_iff _ _).mpr
      intro N
      have hm : N^k ∈ family k β := Or.inl (mem_range_self N)
      have hl := Nat.le_self_pow (by omega : k ≠ 0) N
      exact ⟨_,_,hm,hm,hl,hl,sub_self _⟩
    · apply (mem_iff _ _).mpr
      intro N
      obtain ⟨m,n,hm,_,hf⟩ := hs.1 a hr t ht N
      have hu : N ≤ m^k := hm.trans (Nat.le_self_pow (by omega) _)
      have hx : m^k ∈ family k β := Or.inl (mem_range_self m)
      have hy : ⌊(β*n)^k⌋₊ ∈ family k β := Or.inr (mem_range_self n)
      by_cases hp : 0 ≤ z
      · exact ⟨_,_,hy,hx,by omega,hu,by omega⟩
      · exact ⟨_,_,hx,hy,hu,by omega,by omega⟩

theorem cross_sound {k : ℕ} {β : ℝ} {d : ℕ → ℕ} (hk : 3 ≤ k) (hb : 1 ≤ β)
    (_hd : admissible d) (hs : crossSpec k β d) : sound k β d :=
  sound_of_crossSpec (by omega) hb hs

end Erdos332.Power

import PatchMap

namespace Erdos332.Patch
open Set
open scoped Classical
noncomputable section
set_option autoImplicit false

def separatedCases (P : Set Tape) (F : Tape → Tape) : Prop :=
  ∀ x, (x ∈ P → ∃ q, ∀ z : ℤ, (3:ℤ)^(q:ℕ) ∣ z → z ∈ D_A (ones (F x))) ∧
       (x ∉ P → D_A (ones (F x)) ⊆ {0})

theorem separation {I : Set ℕ} {u g : ℕ → ℕ} (h : budgeted I u g)
    {X Y : Tape → MatrixBits} {P : Set Tape}
    (hp : ∀ x, x ∈ P ↔ ∃ i ∈ I, frequent (X x) i ∧ ¬ frequent (Y x) i) :
    (readout I u X Y) ⁻¹' locus = P ∧ separatedCases P (readout I u X Y) := by
  constructor
  · ext x
    change HasBoundedGaps (D_A (ones (readout I u X Y x))) ↔ _
    rw [ones_readout,signal_iff h,hp]
  intro x
  rw [ones_readout,hp]
  constructor
  · rintro ⟨i,hi,hx,hy⟩
    obtain ⟨q,hq⟩ := good (u := u) hi hx hy
    exact ⟨q,fun z hz => reach hq hz⟩
  · intro hn z hz
    by_contra hne
    obtain ⟨q,hq,_⟩ := (spectrum _ _ (show z ≠ 0 from hne)).mp hz
    exact hn (extract h hq)

theorem at_cap_stack {P : Set Tape} {k : ℕ} (hp : level k P) :
    ∃ F : Tape → Tape, Continuous F ∧ F ⁻¹' locus = P ∧ separatedCases P F ∧
      (∀ x n, width (ones (F x)) n ≤ k) ∧
      ∀ x, ∃ f p, ones (F x) = stack f p := by
  obtain ⟨U,V,ho,ho',he⟩ := hp
  have hb : budgeted (Set.Iio k) (fun _ => 0) (fun _ => k) :=
    fun _ hi _ _ => hi
  have h : ∀ x, x ∈ P ↔ ∃ i ∈ Set.Iio k, frequent (pulse U x) i ∧ ¬ frequent (pulse V x) i := by
    intro x
    rw [he]
    exact exists_congr fun i => and_congr_right fun _ =>
      and_congr (pulse_frequent ho i x).symm (not_congr (pulse_frequent ho' i x).symm)
  obtain ⟨eq,hs⟩ := separation hb h
  refine ⟨readout _ _ _ _,read_continuous _ _ (pulse_continuous U) (pulse_continuous V),
    eq,hs,(fun x n => ?_),fun x => ⟨_,_,ones_readout _ _ _ _ x⟩⟩
  rw [ones_readout]
  exact count hb _ _ _

theorem at_cap {P : Set Tape} {k : ℕ} (hp : level k P) :
    ∃ F : Tape → Tape, Continuous F ∧ F ⁻¹' locus = P ∧ separatedCases P F ∧
      ∀ x n, width (ones (F x)) n ≤ k := by
  obtain ⟨F,hF,he,hs,hw,_⟩ := at_cap_stack hp
  exact ⟨F,hF,he,hs,hw⟩

theorem growing (g : ℕ → ℕ) (hu : ∀ M, ∃ N, ∀ n ≥ N, M ≤ g n)
    {P : Set Tape} (hp : SigmaThree P) :
    ∃ F : Tape → Tape, Continuous F ∧ F ⁻¹' locus = P ∧ separatedCases P F ∧
      (∀ x n, width (ones (F x)) n ≤ g n) ∧
      ∀ x, ∃ f p, ones (F x) = stack f p := by
  obtain ⟨U,ho,he⟩ := hp
  choose wait hwait using hu
  let u := fun i : ℕ => wait (i+1)
  have hb : budgeted Set.univ u g := fun i _ _ hi =>
    hwait (i+1) _ hi
  let Y : Tape → MatrixBits := fun _ _ => false
  have h : ∀ x, x ∈ P ↔ ∃ i ∈ Set.univ, frequent (pulse U x) i ∧ ¬ frequent (Y x) i := by
    intro x
    rw [he]
    have hn (i : ℕ) : ¬ frequent (Y x) i := by
      intro hf
      obtain ⟨s,_,hs⟩ := hf 0
      exact Bool.false_ne_true hs
    simp only [mem_univ,true_and,pulse_frequent ho,hn,not_false_eq_true,and_true]
  obtain ⟨eq,hs⟩ := separation hb h
  refine ⟨readout _ _ _ _,read_continuous _ _ (pulse_continuous U)
    (show Continuous Y from continuous_const),eq,hs,(fun x n => ?_),fun x => ⟨_,_,ones_readout _ _ _ _ x⟩⟩
  rw [ones_readout]
  exact count hb _ _ _

theorem slow (g : ℕ → ℕ) (hg : Monotone g) (hu : ∀ M, ∃ n, M ≤ g n)
    {P : Set Tape} (hp : SigmaThree P) :
    ∃ F : Tape → Tape, Continuous F ∧ F ⁻¹' locus = P ∧ separatedCases P F ∧
      ∀ x n, width (ones (F x)) n ≤ g n := by
  have ht (M : ℕ) : ∃ N, ∀ n ≥ N, M ≤ g n := by
    obtain ⟨N,hN⟩ := hu M
    exact ⟨N,fun _ hn => hN.trans (hg hn)⟩
  obtain ⟨F,hF,he,hs,hw,_⟩ := growing g ht hp
  exact ⟨F,hF,he,hs,hw⟩

theorem no_slow_test (g : ℕ → ℕ) (hg : Monotone g) (hu : ∀ M, ∃ n, M ≤ g n)
    (Q : Set Tape)
    (decides : ∀ x, (∀ n, width (ones x) n ≤ g n) → (x ∈ Q ↔ x ∈ locus)) : ¬ PiThree Q := by
  intro hq
  obtain ⟨F,hF,eq,_,hw⟩ := slow g hg hu sigma_locus
  have he : F ⁻¹' Q = locus := by
    calc F ⁻¹' Q = F ⁻¹' locus := Set.ext fun x => decides _ (hw x)
         _ = locus := eq
  exact not_pi_locus (he ▸ pi_pullback hq hF)

end
end Erdos332.Patch

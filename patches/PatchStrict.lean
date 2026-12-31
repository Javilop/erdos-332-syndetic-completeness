import PatchOptimal

/-! No test dual to the stated finite level works on the width promise,
even when the bound holds at every scale. -/
namespace Erdos332.Patch
open Set
open scoped Classical
noncomputable section
set_option autoImplicit false

theorem evalOpen_isOpen (e : Address → ℕ) (m n : ℕ) : IsOpen (evalOpen e m n) := by
  rw [isOpen_iff_forall_mem_open]
  rintro x ⟨w,hw,hc⟩
  have op : IsOpen {y : Tape | y (e (m,n,w)) = true} :=
    (isOpen_discrete ({true} : Set Bool)).preimage
      (continuous_apply _ : Continuous (fun y : Tape => y (e (m,n,w))))
  refine ⟨_,?_,op.inter (word_open w),hw,hc⟩
  exact fun y h => ⟨w,h.1,h.2⟩

theorem diagonal_level (k : ℕ) : ∃ P : Set Tape, level k P ∧ ¬level k Pᶜ := by
  obtain ⟨e,he⟩ := Countable.exists_injective_nat Address
  let P := {x : Tape | ∃ i < k, (∀ n, x ∈ evalOpen e (2*i) n) ∧
    ¬(∀ n, x ∈ evalOpen e (2*i+1) n)}
  refine ⟨P,⟨fun i => evalOpen e (2*i),fun i => evalOpen e (2*i+1),
    fun _ _ => evalOpen_isOpen _ _ _,fun _ _ => evalOpen_isOpen _ _ _,fun _ => Iff.rfl⟩,?_⟩
  rintro ⟨U,V,ho,ho',hU⟩
  let T (m n : ℕ) := if m % 2 = 0 then U (m/2) n else V (m/2) n
  have ot (m n : ℕ) : IsOpen (T m n) := by
    unfold T
    split
    · exact ho _ _
    · exact ho' _ _
  let x : Tape := fun j => decide (∃ a : Address, e a = j ∧ cylinder a.2.2 ⊆ T a.1 a.2.1)
  have read (m n : ℕ) : x ∈ evalOpen e m n ↔ x ∈ T m n := by
    constructor
    · rintro ⟨w,hw,hc⟩
      obtain ⟨a,ha,hs⟩ := of_decide_eq_true hw
      have ha' := he ha
      subst a
      exact hs hc
    · intro hx
      obtain ⟨w,hw,hs⟩ := subword (ot m n) hx
      exact ⟨w,decide_eq_true ⟨(m,n,w),rfl,hs⟩,hw⟩
  have iff : x ∈ P ↔ x ∈ Pᶜ := by
    rw [hU]
    refine exists_congr fun i => and_congr_right fun _ => ?_
    have a (n : ℕ) : T (2*i) n = U i n := by
      unfold T
      rw [ite_eq_left (by omega),show 2*i/2 = i by omega]
    have b (n : ℕ) : T (2*i+1) n = V i n := by
      unfold T
      rw [ite_eq_right (by omega),show (2*i+1)/2 = i by omega]
    simp only [read,a,b]
  have hn : x ∉ P := fun h => iff.mp h h
  exact hn (iff.mpr hn)

theorem pullback {P : Set Tape} {k : ℕ} (h : level k P) {F : Tape → Tape}
    (hf : Continuous F) : level k (F ⁻¹' P) := by
  obtain ⟨U,V,ho,ho',he⟩ := h
  exact ⟨fun i n => F ⁻¹' (U i n),fun i n => F ⁻¹' (V i n),fun i n => (ho i n).preimage hf,
    fun i n => (ho' i n).preimage hf,fun x => he (F x)⟩

theorem no_dual (k : ℕ) (Q : Set Tape)
    (decides : ∀ x, (∀ n, width (ones x) n ≤ k) → (x ∈ Q ↔ x ∈ locus)) : ¬ level k Qᶜ := by
  intro hq
  obtain ⟨P,hP,hnot⟩ := diagonal_level k
  obtain ⟨F,hF,eq,_,hw⟩ := at_cap hP
  have he : F ⁻¹' Q = P := by
    calc F ⁻¹' Q = F ⁻¹' locus := Set.ext fun x => decides _ (hw x)
         _ = P := eq
  have hp := pullback hq hF
  rw [preimage_compl] at hp
  exact hnot (he ▸ hp)

end
end Erdos332.Patch

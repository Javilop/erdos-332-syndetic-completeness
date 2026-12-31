import PatchUniversal

/-! No bound on the sizes of the finite samples is needed. It is
enough to look at patterns of one fixed span occurring arbitrarily
far out in the test family (the span can depend on the thick set). -/
namespace Erdos332.Patch
open Set
open scoped Classical
noncomputable section
set_option autoImplicit false

def finiteTests (P : Set (Set ℕ)) := ∀ F ∈ P, F.Finite ∧ 2 ≤ F.ncard

def trapped (T : Set ℕ) (F : Set ℕ) := ∀ x ∈ F, ∀ y ∈ F, x < y → y-x ∈ T

def fixedSpan (P : Set (Set ℕ)) (T : Set ℕ) :=
  ∃ d : ℕ, ∀ N, ∃ F ∈ P, ∃ a ∈ F, ∃ b ∈ F,
    a < b ∧ b-a = d ∧ N < a ∧ (∀ x ∈ F, a ≤ x ∧ x ≤ b) ∧ trapped T F

theorem endpoints {F : Set ℕ} (h : F.Finite) (hh : 2 ≤ F.ncard) :
    ∃ a ∈ F, ∃ b ∈ F, a < b ∧ ∀ x ∈ F, a ≤ x ∧ x ≤ b := by
  obtain ⟨x,hx,y,hy,hn⟩ := (one_lt_ncard h).mp hh
  obtain ⟨a,ha,la⟩ := Set.Finite.exists_minimalFor id F h ⟨x,hx⟩
  obtain ⟨b,hb,lb⟩ := Set.Finite.exists_maximalFor id F h ⟨x,hx⟩
  have he (z) (hz : z ∈ F) : a ≤ z ∧ z ≤ b := by
    have hu : z ≤ a → a ≤ z := la hz
    have hv : b ≤ z → z ≤ b := lb hz
    omega
  have := he x hx
  have := he y hy
  exact ⟨a,ha,b,hb,by omega,he⟩

theorem span_iff {P : Set (Set ℕ)} (h : finiteTests P) (T : Set ℕ) :
    (∀ b, blocks P T b) ↔ fixedSpan P T := by
  constructor
  · intro hb
    by_contra hn
    unfold fixedSpan at hn
    push Not at hn
    choose cut hc using hn
    obtain ⟨F,hf,hr⟩ := hb cut
    obtain ⟨a,ha,b,hb,hl,he⟩ := endpoints (h F hf).1 (h F hf).2
    exact hc (b-a) F hf a ha b hb hl rfl (hr _ ha _ hb hl).2 he
      (fun x hx y hy hd => (hr x hx y hy hd).1)
  rintro ⟨d,h⟩ g
  obtain ⟨M,hm⟩ := ((finite_Iic d).image g).exists_le
  obtain ⟨F,hf,a,ha,b,hb,hl,hd,hn,he,ht⟩ := h M
  refine ⟨F,hf,fun x hx y hy hxy => ⟨ht x hx y hy hxy,?_⟩⟩
  have := he x hx
  have := he y hy
  have := hm _ (mem_image_of_mem g (show y-x ∈ Iic d from mem_Iic.mpr (by omega)))
  omega

theorem span_classification {ι : Type} (P : ι → Set (Set ℕ)) (hf : ∀ i, finiteTests (P i)) :
    (∀ A : ι → Set ℕ, (∀ i, two (A i) (P i)) → HasBoundedGaps (joint A)) ↔
      ∀ T : ι → Set ℕ, thick (joined T) → ∃ i, fixedSpan (P i) (T i) := by
  rw [universal]
  constructor
  · intro h T ht
    by_contra! hn
    have ex : ∀ i, ∃ b, ¬blocks (P i) (T i) b :=
      fun i => not_forall.mp (mt (span_iff (hf i) (T i)).mp (hn i))
    choose b hb using ex
    obtain ⟨i,hi⟩ := h T ht b
    exact hb i hi
  intro h T ht b
  obtain ⟨i,hi⟩ := h T ht
  exact ⟨i,(span_iff (hf i) (T i)).mpr hi (b i)⟩

theorem exactly (P : Set (Set ℕ)) (hf : finiteTests P) :
    (∀ A, two A P → HasBoundedGaps (D_A A)) ↔
      ∀ T, thick T → fixedSpan P T := by
  have h := span_classification (fun _ : Unit => P) (fun _ => hf)
  constructor
  · intro hall T ht
    have hu (A : Unit → Set ℕ) (ha : ∀ i, two (A i) P) : HasBoundedGaps (joint A) := by
      have hh : joint A = D_A (A ()) := by
        ext z
        exact ⟨fun h => h (),fun h i => by cases i; exact h⟩
      rw [hh]
      exact hall _ (ha ())
    obtain ⟨_,hi⟩ := h.mp hu (fun _ => T) (by simpa [joined] using ht)
    exact hi
  intro hs A ha
  have hu : ∀ T : Unit → Set ℕ, thick (joined T) → ∃ i, fixedSpan P (T i) := by
    intro T ht
    have he : joined T = T () := by
      ext d
      constructor
      · rintro ⟨⟨⟩,hd⟩
        exact hd
      exact fun hd => ⟨(),hd⟩
    rw [he] at ht
    exact ⟨(),hs _ ht⟩
  simpa [joint] using (h.mpr hu (fun _ => A) (fun _ => ha))

end
end Erdos332.Patch

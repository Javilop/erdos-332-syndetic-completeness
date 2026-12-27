import PowerComplete
import Stream332
import Excursions332

/-! A continuous, constant-preserving normal form for unrestricted Erdős 332.
For any chosen k at least 3 a single real parameter specifies the second
branch. In the output, either there are no positive recurring differences
or they form a full ray starting exactly at the input's optimal gap. -/
noncomputable section
namespace Erdos332.Normal
open Set Staircase
open scoped Classical
set_option autoImplicit false

theorem buffer_prefix {a b : Tape} (C : ℕ) (g : ℕ → ℕ) (n : ℕ)
    (h : agree n a b) : stream a C g n = stream b C g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [stream,stream,ih (fun l hl => h l (by omega)),h n (by omega)]

theorem output_prefix {a b : Tape} (g : ℕ → ℕ) (n : ℕ)
    (h : agree (n+1) a b) : streamScore a g n = streamScore b g n := by
  have E : (fun C => stream a C g n) = (fun C => stream b C g n) :=
    funext fun C => buffer_prefix C g n (fun l hl => h l (by omega))
  have D : (fun C => stream a C g (n+1)) = (fun C => stream b C g (n+1)) :=
    funext fun C => buffer_prefix C g (n+1) h
  let read (u v : ℕ → Buffer) :=
    if w : ∃ C ≤ g n, (u C).level < (v C).level then Nat.find w else g n+1
  change read (fun C => stream a C g n) (fun C => stream a C g (n+1)) =
    read (fun C => stream b C g n) (fun C => stream b C g (n+1))
  rw [E,D]

def labels (g : ℕ → ℕ) (a : Tape) (i : ℕ) : ℕ :=
  let t := Nat.unpair i
  if streamScore a g t.2 ≤ t.1+1 then t.1+1 else i+1

lemma admissible (g : ℕ → ℕ) (a : Tape) : Power.admissible (labels g a) := by
  intro i
  have H := Nat.left_le_pair (Nat.unpair i).1 (Nat.unpair i).2
  rw [Nat.pair_unpair] at H
  simp only [labels]
  split <;> omega

lemma label_prefix {a b : Tape} (g : ℕ → ℕ) (i : ℕ)
    (h : agree (i+1) a b) : labels g a i = labels g b i := by
  have H := Nat.right_le_pair (Nat.unpair i).1 (Nat.unpair i).2
  rw [Nat.pair_unpair] at H
  unfold labels
  simp only [output_prefix g (Nat.unpair i).2 (a:=a) (b:=b) (by intro j hj; apply h; omega)]

lemma cont (g : ℕ → ℕ) : Continuous (labels g) := by
  refine continuous_pi fun i => continuous_iff_continuousAt.mpr fun a => ?_
  apply tendsto_nhds_of_eventually_eq
  exact ((cylinder_open (i+1) a).eventually_mem (x:=a) (fun _ _ => rfl)).mono
    fun b hb => (label_prefix g i hb).symm

variable {k : ℕ} {g : ℕ → ℕ}

lemma label_iff (hg : Grows g) (a : Tape) (s : ℕ) :
    Power.returns (labels g a) (s+1) ↔ Bound (ones a) (s+1) := by
  rw [← stream_recover a g hg]
  constructor
  · intro h N
    obtain ⟨i,hi,e⟩ := h (Nat.pair s N + s + 1)
    have hlarge : Nat.pair s N < i := by omega
    unfold labels at e
    dsimp only at e
    by_cases htest : streamScore a g (Nat.unpair i).2 ≤ (Nat.unpair i).1+1
    · rw [ite_eq_left htest] at e
      have es : (Nat.unpair i).1 = s := by omega
      refine ⟨(Nat.unpair i).2,?_,by omega⟩
      by_contra! hsmall
      have H := Nat.pair_lt_pair_right s hsmall
      rw [← es, Nat.pair_unpair, es] at H
      omega
    · rw [ite_eq_right htest] at e
      omega
  · intro h N
    obtain ⟨j,hj,e⟩ := h N
    exact ⟨Nat.pair s j,hj.trans (Nat.right_le_pair _ _),by simp [labels,e]⟩

lemma bound_mono {A : Set ℕ} {C D : ℕ} (h : Bound A C) (hcd : C ≤ D) : Bound A D := by
  refine ⟨h.1.trans_le hcd,fun z => ?_⟩
  obtain ⟨d,hd,lo,hi⟩ := h.2 z
  exact ⟨d,hd,lo,by omega⟩

def coefficient (k : ℕ) (g : ℕ → ℕ) (a : Tape) : ℝ := Power.beta k (labels g a)
def imageSet (k : ℕ) (g : ℕ → ℕ) (a : Tape) := Power.family k (coefficient k g a)

theorem exact_ray (hk : 3 ≤ k) (hg : Grows g) (a : Tape) (z : ℤ) :
    z ∈ D_A (imageSet k g a) ↔ z = 0 ∨ Bound (ones a) z.natAbs := by
  have H := (Power.realize hk _ (admissible g a)).2.2
  unfold imageSet coefficient
  rw [H]
  constructor
  · rintro (hz|⟨t,c,ht,hc,he⟩)
    · exact Or.inl hz
    right
    cases c with
    | zero =>
      obtain ⟨i,_,e⟩ := hc 0
      have := (admissible g a i).1
      omega
    | succ c =>
      apply bound_mono ((label_iff hg a c).mp hc)
      rw [he]
      simpa using Nat.mul_le_mul_right (c+1) (show 1 ≤ t^k by exact Nat.pow_pos ht)
  · rintro (hz|h)
    · exact Or.inl hz
    have ep := h.1
    refine Or.inr ⟨1,z.natAbs,le_rfl,?_,by simp⟩
    rw [← Nat.sub_add_cancel ep] at h ⊢
    exact (label_iff hg a (z.natAbs-1)).mpr h

theorem preserve (hk : 3 ≤ k) (hg : Grows g) (a : Tape) (C : ℕ) :
    Bound (imageSet k g a) C ↔ Bound (ones a) C := by
  constructor
  · intro h
    obtain ⟨z,hz,lo,hi⟩ := h.2 1
    have H := ((exact_ray hk hg a z).mp hz).resolve_left (by omega)
    exact bound_mono H (by omega)
  · intro h
    have hp := h.1
    refine ⟨hp,fun z => ?_⟩
    by_cases hz : 0 < z
    · refine ⟨max z C, (exact_ray hk hg a _).mpr (Or.inr (bound_mono h ?_)),by omega,by omega⟩
      omega
    by_cases h0 : z+C ≤ 0
    · refine ⟨z, (exact_ray hk hg a _).mpr (Or.inr (bound_mono h ?_)),le_rfl,by omega⟩
      omega
    exact ⟨0,(exact_ray hk hg a _).mpr (Or.inl rfl),by omega,by omega⟩

theorem single_query (hk : 3 ≤ k) (hg : Grows g) (a : Tape) (C : ℕ) (hC : 0 < C) :
    (↑C:ℤ) ∈ D_A (imageSet k g a) ↔ Excursions (ones a) C := by
  rw [excursions_iff, exact_ray hk hg]
  simp [hC.ne']

/-- The transformation is continuous simultaneously in the coefficient
and in the characteristic word of its power branches. -/
theorem normal_form (hk : 3 ≤ k) (hg : Grows g) :
    Continuous (coefficient k g) ∧
    Continuous (fun a => Power.familyTape k (coefficient k g a)) ∧
    ∀ a : Tape, 1 ≤ coefficient k g a ∧ Power.nonIntegral k (coefficient k g a) ∧
      (∀ z : ℤ, z ∈ D_A (imageSet k g a) ↔ z = 0 ∨ Bound (ones a) z.natAbs) ∧
      (∀ C, Bound (imageSet k g a) C ↔ Bound (ones a) C) ∧
      (HasBoundedGaps (D_A (ones a)) ↔ ∃ z ∈ D_A (imageSet k g a), 0 < z) := by
  have hc : Continuous (coefficient k g) :=
    Power.continuous_beta hk (cont g) (admissible g)
  have hl (a : Tape) : 1 ≤ coefficient k g a := Power.one_beta hk (admissible g a)
  have hn (a : Tape) : Power.nonIntegral k (coefficient k g a) :=
    Power.non_integral hk (admissible g a)
  refine ⟨hc, Power.continuous_familyTape (by omega) hc hl hn, fun a =>
    ⟨hl a, hn a, exact_ray hk hg a, preserve hk hg a, ?_⟩⟩
  constructor
  · rintro ⟨C,hC,h⟩
    exact ⟨C,(single_query hk hg a C hC).mpr ((excursions_iff _ _).mpr ⟨hC,h⟩),by omega⟩
  · rintro ⟨z,hz,hz'⟩
    exact ⟨z.natAbs,((exact_ray hk hg a z).mp hz).resolve_left (by omega)⟩

end Erdos332.Normal

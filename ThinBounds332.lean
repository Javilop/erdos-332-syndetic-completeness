import Thinning332
import SlotBounds332

/-! Quantitative estimates for the selected union. The slot counting method
is adapted from Sparse.lean in the same project. Here slots may run in
either spatial order or be absent altogether. -/

noncomputable section
namespace Erdos332.Thinning

open Set Staircase
open scoped Classical
set_option autoImplicit false

def selected (A : Set ℕ) (h : ℕ → ℕ) : Set ℕ := ⋃ v, piece A h v

variable {A : Set ℕ} {h : ℕ → ℕ}

private theorem two (A : Set ℕ) (h : ℕ → ℕ) :
    ∀ i, ∃ x y, ∀ n, Endpt A h i n → n=x ∨ n=y := by
  intro i
  refine ⟨(start A h i).getD 0,(start A h i).getD 0+d i,?_⟩
  rintro n ⟨x,hx,he⟩
  simpa only [hx,Option.getD_some] using he

private theorem covers (A : Set ℕ) (h : ℕ → ℕ) : ∀ n ∈ selected A h, ∃ i, Endpt A h i n := by
  intro n hn
  obtain ⟨_,i,_,ht⟩ := mem_iUnion.mp hn
  exact ⟨i,ht⟩

theorem initial_bound (A : Set ℕ) (hh : Monotone h) (n : ℕ) :
    (selected A h ∩ Iic n).ncard ≤ h n := by
  refine SlotBounds.count (X := selected A h ∩ Iic n) (two A h) (fun x hx => covers A h x hx.1) (fun i _ => i) _ ?_ (fun _ _ _ _ _ _ _ _ he => he)
  intro x hx i ht
  obtain ⟨p,hp,he⟩ := ht
  have hu : x ≤ n := hx.2
  have := ((start_iff A h i p).mp hp).1.1.trans (hh (show p ≤ n by omega))
  have := count_le i
  omega

theorem zero_density (A : Set ℕ) (h : ℕ → ℕ) : BanachZero (selected A h) := by
  apply SlotBounds.zero_density (two A h) ?_ (covers A h)
  intro i j a b hij hj hi
  have := separated hij hj hi
  omega

def tape (h : ℕ → ℕ) (a : Tape) (v : ℕ) : Tape :=
  fun i => decide (i ∈ piece (ones a) h v)

theorem tape_ones (h : ℕ → ℕ) (a : Tape) (v : ℕ) :
    ones (tape h a v) = piece (ones a) h v := by
  ext i
  exact decide_eq_true_iff

theorem anticipation (hh : Monotone h) (a a' : Tape) (v n : ℕ)
    (he : agree (n+h n+1) a a') : tape h a v n = tape h a' v n := by
  have hy : n ∈ piece (ones a) h v ↔ n ∈ piece (ones a') h v := by
    apply piece_local hh
    intro k hk
    simp only [ones,mem_ofPred,he k (by omega)]
  simp only [tape,hy]

theorem continuous_tape (hh : Monotone h) : Continuous (tape h) := by
  apply continuous_pi
  intro v
  apply continuous_pi
  intro n
  apply continuous_iff_continuousAt.mpr
  intro a
  apply (continuousAt_const (y := tape h a v n)).congr_of_eventuallyEq
  have ha : a ∈ {y : Tape | agree (n+h n+1) a y} := fun _ _ => rfl
  exact Filter.mem_of_superset ((cylinder_open _ a).mem_nhds ha)
    (fun y hy => (anticipation hh a y v n hy).symm)

/-- One continuous map, fixed before the input is given, preserving every
recurring difference on every colour and achieving both sparseness bounds. -/
theorem arbitrary_anticipation (h : ℕ → ℕ) (hh : Monotone h) (hg : Grows h) :
    ∃ F : Tape → ℕ → Tape, Continuous F ∧
      (∀ a a' v n, agree (n+h n+1) a a' → F a v n = F a' v n) ∧
      ∀ a, Pairwise (fun i j => Disjoint (ones (F a i)) (ones (F a j))) ∧
        (∀ v, ones (F a v) ⊆ ones a ∧ D_A (ones (F a v)) = D_A (ones a)) ∧
        BanachZero (⋃ v, ones (F a v)) ∧
        ∀ n, ((⋃ v, ones (F a v)) ∩ Iic n).ncard ≤ h n := by
  refine ⟨tape h,continuous_tape hh,anticipation hh,fun a => ?_⟩
  simp only [tape_ones]
  exact ⟨piece_disjoint _ _,fun v => ⟨piece_subset _ _ _,preserves _ hg v⟩,
    zero_density _ _,initial_bound _ hh⟩

end Erdos332.Thinning

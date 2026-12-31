import CountBlocks

/-! Characterization of simultaneous recurrence by relative density in the
finite-dimensional lattice of count vectors. -/
namespace Erdos332.Counts
open Set Erdos332.Patch Erdos332.Probe
open scoped Classical
noncomputable section
set_option autoImplicit false

variable {ι α : Type} {c : ℕ → ι} [Fintype ι]

theorem covers_line (hc : rich c) (S : α → Set (Vec ι))
    (h : net {x | ∀ i, x ∈ tail (S i)}) : HasBoundedGaps {z | ∀ i, z ∈ core c (S i)} := by
  obtain ⟨K,hK⟩ := h
  have hf : {x : Grid ι | ∀ i, x i ∈ Icc (-(K:ℤ)) (K:ℤ)}.Finite :=
    Set.Finite.pi' (fun _ => Set.finite_Icc _ _)
  obtain ⟨d,hd⟩ := low_block hc hf
  let L : ℕ := 3^d
  have hL : 0 < L := Nat.pow_pos (by decide)
  refine ⟨L+L+L,by omega,?_⟩
  intro t
  let a := t+L+L
  let s : ℤ := a-a%(L:ℤ)
  have s₁ : t+L ≤ s := by
    have := Int.emod_lt_of_pos a (show 0 < (L:ℤ) by omega)
    unfold s a at *; omega
  have s₂ : s ≤ t+L+L := by
    have := Int.emod_nonneg a (show (L:ℤ) ≠ 0 by omega)
    unfold s a at *; omega
  have hs : (3:ℤ)^d ∣ s := by
    have hdvd : (↑(3^d:ℕ):ℤ) ∣ a-a%(L:ℤ) := Int.dvd_self_sub_emod
    simpa [s] using hdvd
  obtain ⟨k,u,v,g⟩ := top_multiple c d s hs
  obtain ⟨x,hx,hb⟩ := hK (delta u v)
  obtain ⟨z,p,q,r,e⟩ := hd (x-delta u v) (fun i => hb i)
  have := r.short
  refine ⟨s+z,?_,by unfold L at *; omega, by unfold L at *; omega⟩
  intro i
  apply ((g z p q r).in_core _).mpr
  rw [delta_add,e,sub_add_cancel]
  exact hx i

theorem network (hc : rich c) (S : α → Set (Vec ι)) :
    HasBoundedGaps {z | ∀ i, z ∈ D_A (input c (S i))} ↔
      net {x | ∀ i, x ∈ tail (S i)} := by
  constructor
  · rintro ⟨M,hm,h⟩
    exact covers_grid hc S ⟨M,hm,(exact_window hc S M).1.mp h⟩
  · intro hn
    obtain ⟨M,hm,h⟩ := covers_line hc S hn
    exact ⟨M,hm,(exact_window hc S M).1.mpr h⟩

theorem single (hc : rich c) (S : Set (Vec ι)) :
    HasBoundedGaps (D_A (input c S)) ↔ net (tail S) := by
  simpa only [Set.ofPred_mem_eq,forall_const] using network hc (fun _ : Unit => S)

theorem two_hit (hc : rich c) (S : Set (Vec ι)) :
    (∃ M, 0 < M ∧ two (input c S) (digitTests M)) ↔ net (tail S) :=
  (digit_iff _).symm.trans (single hc S)

omit [Fintype ι] in
theorem thin (c : ℕ → ι) (S : Set (Vec ι)) :
    BanachZero (input c S) ∧
    ∀ x ∈ input c S, ∀ y ∈ input c S, ∀ z ∈ input c S, x+z=2*y → x=y := by
  have hs : input c S ⊆ ternary := by
    rintro a ⟨d,w,h,_⟩
    exact ⟨d,inFan h⟩
  exact ⟨sparse hs,no_three hs⟩

end
end Erdos332.Counts

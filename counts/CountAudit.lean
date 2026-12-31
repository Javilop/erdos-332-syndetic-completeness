import CountNet
import ProbeJoint

/-! Public statements. No definability is needed for these equivalences.
The text gives the effective procedure under an extra input restriction. -/
namespace Erdos332.Counts
open Set Erdos332.Patch Erdos332.Probe
open scoped Classical
noncomputable section
set_option autoImplicit false

variable {ι α : Type} [Fintype ι] {c : ℕ → ι}

/-- Every finite forbidden pattern translates off even the ordinary differences. -/
theorem finite_transfer (hc : rich c) (S : α → Set (Vec ι)) (T : Set ℤ)
    (hf : T.Finite) (h : ∀ z ∈ T, ∃ i, z ∉ core c (S i)) :
    ∃ s : ℤ, ∀ z ∈ T, ∃ i, ¬∃ x ∈ input c (S i), ∃ y ∈ input c (S i), (x:ℤ)-y=s+z :=
  avoid_pattern hc S hf h

/-- All signed widths, including the optimal one. -/
theorem all_widths (hc : rich c) (S : α → Set (Vec ι)) (M : ℕ) :
    (width M (joint (fun i => input c (S i))) ↔
      width M {z | ∀ i, z ∈ core c (S i)}) ∧
    (width M {z | ∀ i, z ∈ ordinary (input c (S i))} ↔
      width M {z | ∀ i, z ∈ core c (S i)}) :=
  exact_window hc S M

/-- The right side has only count-vector arithmetic and membership in the filters. -/
theorem lattice_test (hc : rich c) (S : α → Set (Vec ι)) :
    HasBoundedGaps (joint (fun i => input c (S i))) ↔
    ∃ K : ℕ, ∀ x : Grid ι, ∃ y : Grid ι,
      (∀ j, ∀ N : ℕ, ∃ a ∈ S j, ∃ b ∈ S j, (∀ i, N ≤ a i ∧ N ≤ b i) ∧ delta a b=y) ∧
      ∀ i, -(K:ℤ) ≤ y i-x i ∧ y i-x i ≤ (K:ℤ) :=
  network hc S

/-- The two hits must refer to the same pair across inputs. -/
theorem two_hit_family (hc : rich c) (S : α → Set (Vec ι)) :
    (∃ M, 0 < M ∧ ∀ F ∈ digitTests M, ∃ x ∈ F, ∃ y ∈ F, x < y ∧
       ∀ i, ∃ t : ℕ, t+x ∈ input c (S i) ∧ t+y ∈ input c (S i)) ↔
      net {v | ∀ i, v ∈ tail (S i)} :=
  (joint_iff (fun i => input c (S i))).symm.trans (network hc S)

def cyclic (r : ℕ) (h : 0 < r) (n : ℕ) : Fin r := ⟨n % r,Nat.mod_lt _ h⟩

theorem cyclic_rich (r : ℕ) (h : 0 < r) : rich (cyclic r h) := by
  intro i m
  have := Nat.le_mul_of_pos_left m h
  refine ⟨i.val+r*m,by omega,?_⟩
  apply Fin.ext
  simp [cyclic,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt i.isLt]

theorem cyclic_test (r : ℕ) (h : 0 < r) (S : Set (Vec (Fin r))) :
    HasBoundedGaps (D_A (input (cyclic r h) S)) ↔ net (tail S) :=
  single (cyclic_rich r h) S

theorem cyclic_width (r : ℕ) (h : 0 < r) (S : Set (Vec (Fin r))) (M : ℕ) :
    width M (D_A (input (cyclic r h) S)) ↔ width M (core (cyclic r h) S) := by
  simpa only [Set.ofPred_mem_eq,forall_const] using
    (exact_window (cyclic_rich r h) (fun _ : Unit => S) M).1

theorem cyclic_sparse (r : ℕ) (h : 0 < r) (S : Set (Vec (Fin r))) :
    BanachZero (input (cyclic r h) S) ∧ ∀ x ∈ input (cyclic r h) S,
      ∀ y ∈ input (cyclic r h) S, ∀ z ∈ input (cyclic r h) S, x+z=2*y → x=y :=
  thin _ _

end
end Erdos332.Counts
#print axioms Erdos332.Counts.inFan
#print axioms Erdos332.Counts.counted
#print axioms Erdos332.Counts.widen
#print axioms Erdos332.Counts.Rep.realizePair
#print axioms Erdos332.Counts.Rep.short
#print axioms Erdos332.Counts.makeRep
#print axioms Erdos332.Counts.centered
#print axioms Erdos332.Counts.Rep.more
#print axioms Erdos332.Counts.Rep.force
#print axioms Erdos332.Counts.Rep.required
#print axioms Erdos332.Counts.rec_subset
#print axioms Erdos332.Counts.vec_ind
#print axioms Erdos332.Counts.count_le
#print axioms Erdos332.Counts.fill
#print axioms Erdos332.Counts.signs
#print axioms Erdos332.Counts.recurrent
#print axioms Erdos332.Counts.someRep
#print axioms Erdos332.Counts.bad_entry
#print axioms Erdos332.Counts.blocked.raise
#print axioms Erdos332.Counts.uniform
#print axioms Erdos332.Counts.avoid_pattern
#print axioms Erdos332.Counts.width_mono
#print axioms Erdos332.Counts.detects
#print axioms Erdos332.Counts.exact_window
#print axioms Erdos332.Counts.delta_add
#print axioms Erdos332.Counts.Rep.unique
#print axioms Erdos332.Counts.Rep.low
#print axioms Erdos332.Counts.deep_iff
#print axioms Erdos332.Counts.Rep.in_core
#print axioms Erdos332.Counts.high_any
#print axioms Erdos332.Counts.covers_grid
#print axioms Erdos332.Counts.top
#print axioms Erdos332.Counts.top_multiple
#print axioms Erdos332.Counts.low_block
#print axioms Erdos332.Counts.covers_line
#print axioms Erdos332.Counts.network
#print axioms Erdos332.Counts.single
#print axioms Erdos332.Counts.two_hit
#print axioms Erdos332.Counts.thin
#print axioms Erdos332.Counts.finite_transfer
#print axioms Erdos332.Counts.all_widths
#print axioms Erdos332.Counts.lattice_test
#print axioms Erdos332.Counts.two_hit_family
#print axioms Erdos332.Counts.cyclic_rich
#print axioms Erdos332.Counts.cyclic_test
#print axioms Erdos332.Counts.cyclic_width
#print axioms Erdos332.Counts.cyclic_sparse

import BarLower

namespace Erdos332.Quota.Law.Fixed.Inspection
set_option autoImplicit false

/-! A pending prefix constrains the switch times to a finite set
of nodes. The next pending prefix can only move to their children. -/

variable {W : Shape} {b : Tape} {w s : Node} {x : ℕ}

theorem visited_unique (b : Tape) {n m : ℕ}
    (h : (snapshot b n).length = (snapshot b m).length) :
    snapshot b n = snapshot b m := by
  suffices hh : ∀ i j, i ≤ j → (snapshot b i).length = (snapshot b j).length →
      snapshot b i = snapshot b j by
    rcases le_total n m with hle|hle
    · exact hh _ _ hle h
    exact (hh _ _ hle h.symm).symm
  intro i j hij
  induction j,hij using Nat.le_induction with
  | base => exact fun _ => rfl
  | succ j hle ih =>
    rw [snapshot_step]
    split
    · have h' := hmono b hle
      rw [List.length_cons,snapshot_size,snapshot_size]; omega
    exact ih

theorem reach_level {m : ℕ} (h : ∃ n, m ≤ height b n) :
    ∃ n, (snapshot b n).length = m := by
  have hh := Nat.find_spec h
  have hl : ∀ n < Nat.find h, ¬ m ≤ height b n := fun _ h' => Nat.find_min h h'
  generalize Nat.find h = k at hh hl
  refine ⟨k,?_⟩
  rw [snapshot_size]
  cases k with
  | zero => exact le_antisymm (by exact Nat.zero_le _) hh
  | succ n =>
    have := hl n (Nat.lt_succ_self _)
    rw [tick] at hh ⊢
    split at hh <;> split <;> omega

theorem constrains (hw : tree W) (hf : fails (paths W b) w) :
    ∃ n, (snapshot b n).length = w.length ∧ W (snapshot b n) = true := by
  by_cases hz : w.length = 0
  · exact ⟨0,hz.symm,hw.1⟩
  have hv : validHistory W b := by
    intro n
    by_contra hn
    apply free_width _ _ hf (by decide : 0 < 1) (by omega)
    apply path_limit _ _ (k := n) (v := 0)
    intro i hi
    rw [levelAt,ite_eq_right (fun hx => hn (previous hw hi hx))]
  have hh : ∃ n, w.length ≤ height b n := by
    by_contra! h
    have hu : ¬unbounded b := fun he => by
      obtain ⟨n,hn⟩ := he w.length
      exact (not_lt_of_ge hn.le) (h n)
    obtain ⟨k,j,hj⟩ := frozen_height hu
    have hk := (hj k le_rfl).1
    have := h k
    apply free_width _ _ hf (Nat.succ_pos j) (by omega)
    apply path_limit _ _ (k := k)
    intro i hi
    rw [levelAt,ite_eq_left (hv i),snapshot_size,(hj i hi).1]
  obtain ⟨n,hn⟩ := reach_level hh
  exact ⟨n,hn,hv n⟩

def pool (W : Shape) (w : Node) : Set Node :=
  {s | s.length = w.length ∧ ∃ b, fails (paths W b) w ∧ visited b s}

theorem sits (hw : tree W) (hs : s ∈ pool W w) : W s = true := by
  obtain ⟨hl,b,hf,n,rfl⟩ := hs
  obtain ⟨j,hj,hv⟩ := constrains hw hf
  rwa [visited_unique b (hj.trans hl.symm)] at hv

theorem populated (hw : tree W) (hp : pending (table (testTree W)) w) :
    (pool W w).Nonempty := by
  obtain ⟨b,hb⟩ := (floor_iff ..).mp hp
  obtain ⟨n,hn,_⟩ := constrains hw hb
  exact ⟨_,hn,b,hb,n,rfl⟩

theorem follows (hw : tree W) (hs : s ∈ pool W (x :: w)) :
    ∃ u ∈ pool W w, child (shapeTree W) s u := by
  have hv := sits hw hs
  obtain ⟨hl,b,hf,n,hn⟩ := hs
  cases s with
  | nil => simp at hl
  | cons i s =>
    simp only [List.length_cons,Nat.succ.injEq] at hl
    exact ⟨s,⟨hl,b,(fails_step.mp hf).2,i,(visit_step hn).1⟩,i,rfl,hv⟩

theorem pool_finite (hw : tree W) (w : Node) : (pool W w).Finite := by
  let L : Set Tape := {b | fails (paths W b) w}
  have hc : IsCompact L := ((fails_closed w).preimage
    (tape_cont (causal_distance W))).isCompact
  let U (s : Node) := {b | s.length = w.length ∧ visited b s}
  have ho (s : Node) : IsOpen (U s) := by
    refine isOpen_iff_forall_mem_open.mpr ?_
    rintro a ⟨hl,n,hn⟩
    exact ⟨_,fun b hb => ⟨hl,n,(snapshot_same hb).symm.trans hn⟩,
      (cylinder a n).isOpen,fun _ _ => rfl⟩
  have hu : L ⊆ ⋃ s, U s := by
    intro b hb
    obtain ⟨n,hn,_⟩ := constrains hw hb
    exact Set.mem_iUnion.mpr ⟨_,hn,n,rfl⟩
  obtain ⟨S,hS⟩ := hc.elim_finite_subcover _ ho hu
  refine S.finite_toSet.subset ?_
  rintro s ⟨hl,b,hb,n,rfl⟩
  obtain ⟨s,hs,hh⟩ := Set.mem_iUnion₂.mp (hS (show b ∈ L from hb))
  obtain ⟨he,k,rfl⟩ := hh
  rwa [visited_unique b (hl.trans he.symm)]

end Erdos332.Quota.Law.Fixed.Inspection

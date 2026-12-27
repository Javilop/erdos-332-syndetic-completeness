import Dichotomy332

/-! No modulus of divergence is needed for the unbounded anticipation theorem.
At each potential start x use only the public schedule on [x,2*x], allowing
for a possible dip at the other endpoint. This version does not use a tail
infimum over the public schedule, even when the schedule is not monotone. -/

namespace Erdos332.Anticipation

open Set Staircase Thinning
set_option autoImplicit false

/-- A safe local horizon at the left endpoint. -/
def margin (h : ℕ → ℕ) (x : ℕ) : ℕ :=
  Nat.findGreatest (fun t => ∀ j ≤ t, t ≤ h (x+j)) x

theorem margin_safe (h : ℕ → ℕ) (x : ℕ) :
    ∀ j ≤ margin h x, margin h x ≤ h (x+j) :=
  Nat.findGreatest_spec (P := fun t => ∀ j ≤ t, t ≤ h (x+j))
    (Nat.zero_le x) (fun _ _ => Nat.zero_le _)

theorem margin_grows {h : ℕ → ℕ} (hh : Grows h) : Grows (margin h) := by
  intro t
  obtain ⟨N,hN⟩ := hh t
  exact ⟨t+N,fun x hx => Nat.le_findGreatest (by omega) (fun j _ => hN (x+j) (by omega))⟩


/-- A fixed finite computation for a given schedule, input, colour and index. -/
def machine (h : ℕ → ℕ) (a : Tape) (v n : ℕ) : Bool :=
  readAt (margin h) n (h n) v (fun j => a j.val)

theorem machine_reads (h : ℕ → ℕ) (v : ℕ) : Reads h (fun a => machine h a v) := by
  intro a a' n he
  exact congrArg (readAt (margin h) n (h n) v) (funext fun j => he j.val j.isLt)

theorem machine_eq (h : ℕ → ℕ) (a : Tape) (v : ℕ) :
    machine h a v = Thinning.tape (margin h) a v := by
  funext n
  apply readAt_spec
  intro x hx hr
  have he := margin_safe h x (n-x) hr
  rwa [Nat.add_sub_of_le hx] at he

theorem machine_parts (h : ℕ → ℕ) (a : Tape) :
    Pairwise (fun i j => Disjoint (ones (machine h a i)) (ones (machine h a j))) ∧
    (∀ v, ones (machine h a v) ⊆ ones a) ∧ BanachZero (⋃ v, ones (machine h a v)) := by
  simp only [machine_eq,tape_ones]
  exact ⟨piece_disjoint _ _,piece_subset _ _,zero_density _ _⟩

/-- This particular explicit procedure succeeds at exactly the same schedules
as the existence of *any* rule for the much weaker two-part problem. -/
theorem effective_iff (h : ℕ → ℕ) :
    (∀ (a : Tape) (v : ℕ), D_A (ones (machine h a v)) = D_A (ones a)) ↔ Grows h := by
  constructor
  · intro hm
    apply (universal_iff h).mp
    refine ⟨fun a => machine h a 0,machine_reads h 0,fun a ha => ?_⟩
    obtain ⟨hd,hp,_⟩ := machine_parts h a
    have hv (v : ℕ) (X : Set ℕ) (hs : ones (machine h a v) ⊆ X) :
        HasBoundedGaps (D_A X) := by
      have h' : HasBoundedGaps (D_A (ones (machine h a v))) := by rwa [hm]
      obtain ⟨C,hC⟩ := h'
      exact ⟨C,Online.bound_mono hs hC⟩
    exact ⟨hv 0 _ (fun n hn => ⟨hp 0 hn,hn⟩),
      hv 1 _ (fun n hn => ⟨hp 1 hn,disjoint_left.mp (hd (by decide : (1:ℕ) ≠ 0)) hn⟩)⟩
  · intro hh a v
    rw [machine_eq,tape_ones]
    exact preserves _ (margin_grows hh) _

end Erdos332.Anticipation

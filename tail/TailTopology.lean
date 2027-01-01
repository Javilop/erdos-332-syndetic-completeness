import TailLimit
import Diagonal

namespace Erdos332.Quota.Law.Fixed.Inspection.Tail
set_option autoImplicit false

/-! The two topologies of the same finite test.
An anchored window gives a countable union of closed sets.
Searching for the translate adds one open choice. -/

variable {k t R : ℕ}

def cylinderAt (k R u : ℕ) := {a : Tape |
  test (trim (points a) (u+R)) (u+horizon R) k R}

theorem finite_at (k R u : ℕ) : IsClopen (cylinderAt k R u) := by
  let N := u+horizon R
  let P (a : Tape) := test (trim (points a) (u+R)) N k R
  have he (a b : Tape) (h : ∀ i < N, a i = b i) : P a ↔ P b := by
    refine local_test ?_
    intro i hi
    simp only [trim,Set.mem_ofPred_eq,points,h i hi]
  exact ⟨isOpen_compl_iff.mp
    (open_local (P := fun a => ¬P a) N (fun a b h => mt (he a b h).mpr)),
      open_local N (fun a b h => (he a b h).mp)⟩

def waitFor (k t : ℕ) := {a : Tape | ∀ R ≥ t, inspect (points a) k R}

theorem wait_closed (k t : ℕ) : IsClosed (waitFor k t) := by
  have he : waitFor k t = ⋂ R : {i : ℕ // t ≤ i}, cylinderAt k R.val 0 := by
    ext a
    simp [waitFor,cylinderAt,inspect]
  rw [he]
  exact isClosed_iInter fun _ => (finite_at ..).isClosed

def sigmaTwo (P : Set Tape) :=
  ∃ K : ℕ → Set Tape, (∀ n, IsClosed (K n)) ∧ ∀ x, x ∈ P ↔ ∃ n, x ∈ K n

theorem anchored_upper (k : ℕ) :
    sigmaTwo {a | ∃ t, ∀ R ≥ t, inspect (points a) k R} :=
  ⟨waitFor k,wait_closed k,fun _ => Iff.rfl⟩

theorem eventual_upper : sigmaTwo {a | eventual (points a)} := by
  have he : {a | eventual (points a)} = {a | ∃ t, ∀ R ≥ t, inspect (points a) 2 R} := by
    ext a
    simp only [Set.mem_ofPred_eq,eventual,two]
  rw [he]
  exact anchored_upper _

theorem stable_upper : sigmaTwo {a | stable (points a)} := by
  refine ⟨fun n => waitFor (Nat.unpair n).1 (Nat.unpair n).2,
    fun _ => wait_closed ..,fun a => ?_⟩
  constructor
  · rintro ⟨l,x,h⟩
    exact ⟨Nat.pair l x,by simp only [Nat.unpair_pair]; exact h⟩
  rintro ⟨n,h⟩
  exact ⟨_,_,h⟩

theorem lifted_upper : SigmaThree {a | lifted (points a)} := by
  let U (n i : ℕ) := ⋃ u, cylinderAt (Nat.unpair n).1 ((Nat.unpair n).2+i) u
  refine ⟨U,fun _ _ => isOpen_iUnion (fun _ => (finite_at ..).isOpen),fun a => ?_⟩
  constructor
  · rintro ⟨l,x,h⟩
    refine ⟨Nat.pair l x,fun i => ?_⟩
    unfold U
    rw [Nat.unpair_pair]
    exact Set.mem_iUnion.mpr (h (x+i) (by omega))
  rintro ⟨n,h⟩
  refine ⟨(Nat.unpair n).1,(Nat.unpair n).2,fun r hr => ?_⟩
  have he := h (r-(Nat.unpair n).2)
  unfold U at he
  rw [Nat.add_sub_of_le hr] at he
  exact Set.mem_iUnion.mp he

theorem reduce_fin {P : Set Tape} (hp : sigmaTwo P) :
    ∃ f : Tape → Tape, Continuous f ∧ ∀ a, eventuallyZero (f a) ↔ a ∈ P := by
  obtain ⟨K,hc,h⟩ := hp
  let U (_ : ℕ) (n : ℕ) := (K n)ᶜ
  let f (a : Tape) (n : ℕ) := pulse U a (0,n)
  refine ⟨f,continuous_pi (fun i => (continuous_apply _).comp (pulse_continuous U)),fun a => ?_⟩
  have he : ¬frequent (pulse U a) 0 ↔ a ∈ P := by
    rw [pulse_frequent (fun _ n => (hc n).isOpen_compl),h]
    simp
  rw [← he]
  unfold frequent eventuallyZero
  push Not
  simp [f]

end Erdos332.Quota.Law.Fixed.Inspection.Tail

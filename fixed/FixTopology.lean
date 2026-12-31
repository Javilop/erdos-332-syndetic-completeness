import FixCofinal
import Mathlib.Topology.Clopen
import Mathlib.Topology.Constructions.SumProd

/-! The lower-limit condition is a countable union of closed sets in the
ordinary product topology. Finiteness of each column is essential here. -/
namespace Erdos332.Quota.Law.Fixed
set_option autoImplicit false

theorem cylinder (a : Tape) (U : ℕ) :
    IsClopen {b : Tape | ∀ i < U, a i = b i} := by
  have he : {b : Tape | ∀ i < U, a i = b i} =
      ⋂ i ∈ Set.Iio U, ((fun b : Tape => b i) ⁻¹' {x | a i = x}) := by
    ext b
    simp
    exact ⟨fun h i hi => (h i hi).symm,fun h i hi => (h i hi).symm⟩
  rw [he]
  exact (Set.finite_Iio U).isClopen_biInter
    (fun i _ => (isClopen_discrete _).preimage (continuous_apply i))

theorem open_local {P : Tape → Prop} (U : ℕ)
    (h : ∀ a b, (∀ i < U, a i = b i) → (P a → P b)) : IsOpen {a | P a} := by
  rw [isOpen_iff_forall_mem_open]
  intro a ha
  exact ⟨_,fun b hb => h a b hb ha,(cylinder a U).isOpen,fun _ _ => rfl⟩

theorem one_clopen (m : ℕ) (R : Panel) : IsClopen {a : Tape | wins a m R} := by
  let U := after 0 R.flatten
  have he (a b : Tape) (h : ∀ i < U, a i = b i) : wins a m R ↔ wins b m R := by
    rw [← test_iff,← test_iff,test_same (b := b) _ _ (fun i hi => h i (after_gt hi _))]
  exact ⟨isOpen_compl_iff.mp (open_local (P := fun a => ¬wins a m R) U
    (fun a b h => mt (he a b h).mpr)),open_local U (fun a b h => (he a b h).mp)⟩

theorem column_clopen (m t : ℕ) : IsClopen {a : Tape | hit a m t} := by
  obtain ⟨U,hU⟩ := finite_column t
  have hf : {c | issued t c}.Finite :=
    (Set.finite_Iic U).subset (fun _ hc => hU _ hc)
  have he : {a : Tape | hit a m t} =
      ⋃ c ∈ {c | issued t c}, {a | wins a m (bank (t+1) c)} := by
    ext a
    simp [hit]
  rw [he]
  exact hf.isClopen_biUnion (fun _ _ => one_clopen ..)

def tailClass (q : ℕ × ℕ) := {a : Tape | ∀ t ≥ q.2, hit a (q.1+1) t}

theorem tail_closed (q : ℕ × ℕ) : IsClosed (tailClass q) := by
  have he : tailClass q = ⋂ t : {n : ℕ // q.2 ≤ n}, {a | hit a (q.1+1) t.val} := by
    ext a
    simp [tailClass]
  rw [he]
  exact isClosed_iInter fun _ => (column_clopen ..).isClosed

def condition (a : Tape) := ∃ m : ℕ, 0 < m ∧ lower a m

theorem countable_closed :
    (∀ i, IsClosed (tailClass i)) ∧ {a | condition a} = ⋃ i, tailClass i := by
  refine ⟨tail_closed,?_⟩
  ext a
  rw [Set.mem_ofPred_eq,Set.mem_iUnion]
  constructor
  · rintro ⟨m,hm,k,hk⟩
    exact ⟨(m-1,k),by simpa only [tailClass,Set.mem_ofPred_eq,Nat.sub_add_cancel hm] using hk⟩
  rintro ⟨q,hq⟩
  exact ⟨q.1+1,Nat.succ_pos _,q.2,hq⟩

def erdos_332.answer (A : Set ℕ) : Prop := condition (tape A)

theorem erdos_332 (A : Set ℕ) : erdos_332.answer A → HasBoundedGaps (D_A A) := by
  rintro ⟨m,hm,h⟩
  exact ⟨m,hm,lower_bound (tape_reads _) hm h⟩

theorem sufficient_re {A : Set ℕ} (h : REPred (fun n => n ∈ A)) :
    erdos_332.answer A ↔ HasBoundedGaps (D_A A) := by
  refine ⟨erdos_332 A,?_⟩
  rintro ⟨m,hm,hw⟩
  exact ⟨m,hm,lower_re h (exact_target hw)⟩

end Erdos332.Quota.Law.Fixed

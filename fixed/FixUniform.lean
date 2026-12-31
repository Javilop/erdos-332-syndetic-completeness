import FixTopology

/-! A uniformly effective countable union of closed sets is specified
by tests of the first n bits, at every n, with an existential row index.
The tests in this lower bound need not be increasing. -/
namespace Erdos332.Quota.Law.Fixed
open Computable
set_option autoImplicit false

def atPrefix (R : Rule) := ∀ i n A B, (∀ j < n, j ∈ A ↔ j ∈ B) → (R i n A ↔ R i n B)
def acceptsClosed (R : Rule) (A : Set ℕ) := ∃ i, ∀ n, R i n A
def safeClosed (R : Rule) := ∀ A, acceptsClosed R A → HasBoundedGaps (D_A A)

theorem sparse_reject {R : Rule} (hh : safeClosed R) (he : effective R) :
    ∃ f : ℕ × List ℕ → ℕ, Computable f ∧ ∀ i l, ¬R i (f (i,l)) (asSet l) := by
  obtain ⟨b,hb,h⟩ := he
  let P (p : ℕ × List ℕ) (n : ℕ) := b (p.1,n,p.2) = false
  have ht (p : ℕ × List ℕ) : ∃ n, P p n := by
    by_contra! hN
    have hu : ∀ n, R p.1 n (asSet p.2) := by
      intro n
      exact (h p.1 n p.2).mp (Bool.eq_true_of_not_eq_false (hN n))
    obtain ⟨_,_,hw⟩ := hh _ ⟨p.1,hu⟩
    exact (exact_target hw).1 (List.finite_toSet p.2)
  have hc : ComputablePred (fun v : (ℕ × List ℕ) × ℕ => P v.1 v.2) := by
    apply Computable.computablePred
    exact Primrec.eq.decide.to_comp.comp
      (hb.comp (pair (fst.comp fst) (pair snd (snd.comp fst)))) (const false)
  refine ⟨_,Computable.find hc ht,fun i l hi => ?_⟩
  have hn := (h i _ l).mpr hi
  have hv : b (i,Nat.find (ht (i,l)),l) = false := Nat.find_spec (ht (i,l))
  simp [hv] at hn

abbrev Builder := ℕ × List ℕ → ℕ
def build (f : Builder) : ℕ → List ℕ :=
  Nat.rec [] (fun i l => extend l i (f (i,l)))
def built (f : Builder) (i : ℕ) := f (i,build f i)

theorem builds (f : Builder) (i : ℕ) : build f i = footprint (built f) i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [footprint_succ,← ih]
    rfl

theorem cbuild {f : Builder} (hf : Computable f) : Computable (build f) := by
  let step (_ : ℕ) (p : ℕ × List ℕ) := extend p.2 p.1 (f p)
  have hs : Computable₂ step :=
    to₂ <| pextend.to_comp.comp (pair (snd.comp snd) (pair (fst.comp snd) (hf.comp snd)))
  exact nat_rec Computable.id (const []) hs

variable {x : ℕ → ℕ}

theorem harvest_mem (n : ℕ) : n ∈ harvest x ↔ ∃ j, n = x j ∨ n = x j + gap j := by
  constructor
  · rintro ⟨k,hk⟩
    obtain ⟨j,_,hj⟩ := (in_footprint x n k).mp hk
    exact ⟨j,hj⟩
  rintro ⟨j,hj⟩
  exact ⟨j+1,(in_footprint ..).mpr ⟨j,Nat.lt_succ_self _,hj⟩⟩

theorem computable_harvest {f : Builder} (hf : Computable f) (h : ∀ j, j ≤ built f j) :
    Computable (tape (harvest (built f))) := by
  apply (pcontains.to_comp.comp ((cbuild hf).comp Primrec.succ.to_comp) Computable.id).of_eq
  intro n
  apply Bool.eq_iff_iff.mpr
  rw [contains_mem,tape_reads,builds,harvest_mem]
  change n ∈ footprint (built f) (n+1) ↔ _
  rw [in_footprint]
  refine ⟨?_,?_⟩
  · rintro ⟨j,_,hj⟩
    exact ⟨j,hj⟩
  rintro ⟨j,hj⟩
  have := h j
  exact ⟨j,by omega,hj⟩

end Erdos332.Quota.Law.Fixed

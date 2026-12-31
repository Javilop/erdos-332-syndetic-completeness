import FixLibrary

/-! A positive projection uses any one finite list of present positions.
An extra numerical witness can include the time of a computation. -/
namespace Erdos332.Quota.Law.Fixed
set_option autoImplicit false

def projection (B A : Set ℕ) : Prop :=
  ∃ P : Readout, Primrec P ∧ ∀ e, e ∈ B ↔
    ∃ c l, asSet l ⊆ A ∧ P (e,c,l) = true

def nonhalting : Set ℕ := {e | ¬stops e}

def witness (m K : ℕ) : Readout := fun p =>
  !(seen p.1 p.2.1) && tryPanel (p.2.2,m,bank (p.1+K+1) p.2.1)

theorem pwitness (m K : ℕ) : Primrec (witness m K) := by
  open Primrec in
    exact Primrec.and.comp (Primrec.not.comp (pseen.comp fst (fst.comp snd)))
      (ptryPanel.comp (pair (snd.comp snd) (pair (const m)
        (pbank.comp (succ.comp (nat_add.comp fst (const K))) (fst.comp snd)))))

theorem wins_finite (m : ℕ) (R : Panel) (A : Set ℕ) :
    wins (tape A) m R ↔ ∃ l, asSet l ⊆ A ∧ tryPanel (l,m,R) = true := by
  classical
  constructor
  · intro h
    let l := R.flatten.filter (fun n => decide (n ∈ A))
    have hh (n : ℕ) : n ∈ asSet l ↔ n ∈ R.flatten ∧ n ∈ A := by
      simp only [asSet,l,Set.mem_ofPred,List.mem_filter,decide_eq_true_eq]
    refine ⟨l,fun n hn => ((hh n).mp hn).2,?_⟩
    change test (contains l) m R = true
    rw [test_same (b := tape A),test_iff]
    · exact h
    intro i hi
    apply Bool.eq_iff_iff.mpr
    rw [contains_mem,tape_reads,hh,and_iff_right hi]
  rintro ⟨l,hl,hh⟩ s hs
  change test (contains l) m R = true at hh
  rw [finite_tape,test_iff] at hh
  exact le_trans (hh s hs) (Nat.mul_le_mul_left _ (subcount hl s))

variable {A : Set ℕ} {m K : ℕ}

theorem project_failure (h : searchHalt (tape A) m K) : projection nonhalting A := by
  refine ⟨witness m K,pwitness ..,fun e => ?_⟩
  change (¬stops e) ↔ _
  rw [h e]
  simp only [witness,Bool.and_eq_true,Bool.not_eq_true']
  constructor
  · rintro ⟨c,hc,hw⟩
    obtain ⟨l,hl,ht⟩ := (wins_finite ..).mp hw
    exact ⟨c,l,hl,hc,ht⟩
  rintro ⟨c,l,hl,hc,ht⟩
  exact ⟨c,hc,(wins_finite ..).mpr ⟨l,hl,ht⟩⟩

theorem positive_exact (hn : ¬projection nonhalting A) (hm : 0 < m) :
    (scores row (tape A) m ↔ exactWidth A m) ∧
    (clears row (tape A) m ↔ exactWidth A m) := by
  have ha : avoidsHalt (tape A) := fun _ _ h => hn (project_failure h)
  have he := exact_at (tape_reads A) ha hm
  exact ⟨he,fixed_sound (tape_reads A) hm,fun h => widen hm (he.mpr h)⟩

theorem positive_criterion (hn : ¬projection nonhalting A) :
    majorityAt row (tape A) ↔ HasBoundedGaps (D_A A) := by
  refine ⟨fixed_rule _,?_⟩
  rintro ⟨m,hm,hw⟩
  exact ⟨m,hm,(positive_exact hn hm).1.mpr hw⟩

end Erdos332.Quota.Law.Fixed

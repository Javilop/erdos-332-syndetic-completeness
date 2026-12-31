import FixMaximal

/-! Composition of positive projections and the unique largest
class closed under such projections admitting a fixed positive rule. -/
namespace Erdos332.Quota.Law.Fixed
set_option autoImplicit false

abbrev Request := ℕ × ℕ × List ℕ
abbrev Ledger := List Request

def debit (w : Ledger) := w.flatMap (fun q => q.2.2)
def credit (w : Ledger) := w.map Prod.fst
def invoices (n : ℕ) := Denumerable.ofNat Ledger (right n)
def assemble (P Q : Readout) : Readout := fun v =>
  let w := invoices v.2.1
  decide (v.2.2 = debit w) && (w.all P && Q (v.1,left v.2.1,credit w))

theorem passemble {P Q : Readout} (hp : Primrec P) (hq : Primrec Q) :
    Primrec (assemble P Q) := by
  open Primrec in
    have hw : Primrec (fun v : Request => invoices v.2.1) :=
      (Primrec.ofNat _).comp (pright.comp (fst.comp snd))
    have hd : Primrec (fun v : Request => debit (invoices v.2.1)) :=
      list_flatMap hw ((snd.comp (snd.comp snd)).to₂)
    have hc : Primrec (fun v : Request => credit (invoices v.2.1)) :=
      list_map hw ((fst.comp snd).to₂)
    exact Primrec.and.comp (Primrec.eq.decide.comp (snd.comp snd) hd)
      (Primrec.and.comp (list_all hw (hp.comp snd).to₂)
        (hq.comp (pair fst (pair (pleft.comp (fst.comp snd)) hc))))

variable {A B D : Set ℕ} {P Q : Readout}

def presents (P : Readout) (B A : Set ℕ) :=
  ∀ n, n ∈ B ↔ ∃ j l, asSet l ⊆ A ∧ P (n,j,l) = true

theorem ledger_iff (hp : presents P B A) (l : List ℕ) :
    asSet l ⊆ B ↔ ∃ w : Ledger, credit w = l ∧ asSet (debit w) ⊆ A ∧ w.all P = true := by
  constructor
  · intro hl
    induction l with
    | nil => exact ⟨[],rfl,by simp [asSet,debit],rfl⟩
    | cons x l ih =>
      obtain ⟨j,r,hr,hj⟩ := (hp x).mp (hl List.mem_cons_self)
      obtain ⟨w,hw,ha,hh⟩ := ih (fun _ hm => hl (List.mem_cons_of_mem _ hm))
      refine ⟨(x,j,r)::w,?_,?_,?_⟩
      · change x :: credit w = _
        rw [hw]
      · intro n hn
        change n ∈ r ++ debit w at hn
        exact (List.mem_append.mp hn).elim (fun h => hr h) (fun h => ha h)
      simp [hj,hh]
  rintro ⟨w,rfl,ha,hh⟩ n hn
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hn
  refine (hp q.1).mpr ⟨q.2.1,q.2.2,?_,List.all_eq_true.mp hh q hq⟩
  intro i hi
  exact ha (List.mem_flatMap.mpr ⟨q,hq,hi⟩)

theorem projection_trans (hp : projection B A) (hq : projection D B) :
    projection D A := by
  obtain ⟨p,hp,h⟩ := hp
  obtain ⟨q,hq,h'⟩ := hq
  refine ⟨assemble p q,passemble hp hq,fun n => ?_⟩
  rw [h' n]
  constructor
  · rintro ⟨j,l,hl,hj⟩
    obtain ⟨w,rfl,ha,hw⟩ := (ledger_iff h l).mp hl
    refine ⟨Nat.pair j (Encodable.encode w),debit w,ha,?_⟩
    simp only [assemble,invoices,(digits ..).1,(digits ..).2,Denumerable.ofNat_encode,
      decide_eq_true_eq,Bool.and_eq_true]
    exact ⟨True.intro,hw,hj⟩
  rintro ⟨c,l,hl,hc⟩
  simp only [assemble,decide_eq_true_eq,Bool.and_eq_true] at hc
  obtain ⟨rfl,ht,hu⟩ := hc
  exact ⟨left c,credit (invoices c),(ledger_iff h _).mpr ⟨_,rfl,hl,ht⟩,hu⟩

def maximal : Family := {A | ¬projection nonhalting A}

theorem downward_maximal : downward maximal :=
  fun _ ha _ hp hq => ha (projection_trans hp hq)

theorem largest : downward maximal ∧ exactOn maximal ∧
    ∀ C : Family, downward C → capturable C → C ⊆ maximal := by
  refine ⟨downward_maximal,fun _ h _ hm => positive_exact h hm,?_⟩
  intro C hc hg A ha hp
  exact obstruction hc hg (hc A ha _ hp)

end Erdos332.Quota.Law.Fixed

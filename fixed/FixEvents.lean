import FixFinder

/-! Express a successful placement by a finite union of positive cylinders.
Enumerate potential evidence by a joint code for a placement and a list. -/
namespace Erdos332.Quota.Law.Fixed
open Primrec
open Denumerable
set_option autoImplicit false

abbrev Query := List (List ℕ)
def holds (Q : Query) (A : Set ℕ) : Prop := ∃ l ∈ Q, asSet l ⊆ A
def bill (r : ℕ) := Denumerable.ofNat (List ℕ) (right r)
def invoice (m t r : ℕ) := tryPanel (bill r,m,bank (t+1) (left r))
def menu (m t z : ℕ) : Query :=
  (List.range (z+1)).flatMap (fun r => bif invoice m t r then [bill r] else [])

theorem pbill : Primrec bill := (Primrec.ofNat _).comp pright
theorem pinvoice (m : ℕ) : Primrec₂ (invoice m) :=
  to₂ <| ptryPanel.comp (pair (pbill.comp snd) (pair (const m)
    (pbank.comp (succ.comp fst) (pleft.comp snd))))

theorem pmenu (m : ℕ) : Primrec₂ (menu m) :=
  to₂ <| list_flatMap (list_range.comp (succ.comp snd))
    (to₂ <| Primrec.cond ((pinvoice m).comp (fst.comp fst) snd)
      (list_cons.comp (pbill.comp snd) (const [])) (const []))

theorem menu_iff (m t z : ℕ) (A : Set ℕ) :
    holds (menu m t z) A ↔ ∃ r ≤ z, asSet (bill r) ⊆ A ∧ invoice m t r = true := by
  constructor
  · rintro ⟨l,hl,hh⟩
    obtain ⟨r,hr,h⟩ := List.mem_flatMap.mp hl
    have hu := List.mem_range.mp hr
    cases he : invoice m t r with
    | false => simp [he] at h
    | true =>
      simp [he] at h
      exact ⟨r,by omega,h ▸ hh,he⟩
  rintro ⟨r,hr,hl,he⟩
  exact ⟨bill r,List.mem_flatMap.mpr ⟨r,List.mem_range.mpr (by omega),by simp [he]⟩,hl⟩

theorem menu_mono {m t z y : ℕ} {A : Set ℕ} (h : z ≤ y) (hh : holds (menu m t z) A) :
    holds (menu m t y) A := by
  obtain ⟨r,hr,hb,hi⟩ := (menu_iff ..).mp hh
  exact (menu_iff ..).mpr ⟨r,hr.trans h,hb,hi⟩

theorem menu_success {m t z : ℕ} {A : Set ℕ} (h : holds (menu m t z) A) :
    ∃ c ≤ z, wins (tape A) m (bank (t+1) c) := by
  obtain ⟨r,hr,hb,hi⟩ := (menu_iff ..).mp h
  have hl : left r ≤ r := Nat.unpair_left_le r
  exact ⟨left r,hl.trans hr,(wins_finite ..).mpr ⟨_,hb,hi⟩⟩

theorem menu_exists {m t : ℕ} {A : Set ℕ} (h : target A m) :
    ∃ z, holds (menu m t z) A := by
  obtain ⟨c,hc⟩ := available (tape_reads _) h (t+1)
  obtain ⟨l,hl,hp⟩ := (wins_finite ..).mp hc
  let r := Nat.pair c (Encodable.encode l)
  refine ⟨r,(menu_iff ..).mpr ⟨r,le_rfl,?_⟩⟩
  simpa only [invoice,bill,r,(digits ..).1,(digits ..).2,ofNat_encode] using And.intro hl hp

end Erdos332.Quota.Law.Fixed

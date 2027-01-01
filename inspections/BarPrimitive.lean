import BarTable

namespace Erdos332.Quota.Law.Fixed.Inspection
set_option autoImplicit false

/-! The finite table is primitive recursive whenever the original
checks are. The bounds on requested widths are variable inputs. -/
open Primrec

theorem ptrial : Primrec (fun p : List ℕ × Request × ℕ => trial p.1 p.2.1 p.2.2) := by
  let R (p : List ℕ × Request × ℕ) := bank (p.2.1.2+1) p.2.2
  have hr : Primrec R :=
    pbank.comp (succ.comp (snd.comp (fst.comp snd))) (snd.comp snd)
  let m (p : List ℕ × Request × ℕ) := p.2.1.1 + 1
  have hm : Primrec m := succ.comp (fst.comp (fst.comp snd))
  let v (p : List ℕ × Request × ℕ) (s : Cell) :=
    decide ((m p+1)*s.length ≤ 2*price (m p)*count (contains p.1) s)
  have hv : Primrec₂ v :=
    to₂ <| nat_le.decide.comp
      (nat_mul.comp ((succ.comp hm).comp fst) (list_length.comp snd))
      (nat_mul.comp ((nat_mul.comp (const 2) (nat_max.comp (const 1) hm)).comp fst)
        ((pcount pcontains).comp (fst.comp fst) snd))
  exact list_all hr hv

theorem pinspect : Primrec (fun p : List ℕ × Batch × ℕ => inspect p.1 p.2.1 p.2.2) := by
  let m (p : (List ℕ × Batch × ℕ) × Request) := p.1.2.2
  have hm : Primrec m := snd.comp (snd.comp fst)
  let f (p : (List ℕ × Batch × ℕ) × Request) (c : ℕ) := trial p.1.1 p.2 c
  have hf : Primrec₂ f :=
    to₂ <| ptrial.comp (pair (fst.comp (fst.comp fst)) (pair (snd.comp fst) snd))
  exact list_any (fst.comp snd) (list_any (list_range.comp (succ.comp hm)) hf).to₂

theorem ptable {P : Sensor} (hp : Primrec₂ P) : Primrec₂ (table P) := by
  let s (p : (Batch × ℕ) × List ℕ) (i : ℕ) := P i (snapshot (contains p.2) i)
  have hs : Primrec₂ s :=
    to₂ <| hp.comp snd (psnapshot.comp (snd.comp fst) snd)
  let b (p : (Batch × ℕ) × List ℕ) := p.1.2
  have hb : Primrec b := snd.comp fst
  have hu : Primrec (fun p => (List.range (b p+1)).all (s p)) :=
    list_all (list_range.comp (succ.comp hb)) hs
  have hw : Primrec (fun p => inspect (snapshot (contains p.2) (b p)) p.1.1 (b p)) :=
    pinspect.comp (pair (psnapshot.comp snd hb) (pair (fst.comp fst) hb))
  exact (list_all (palInputs.comp snd) (Primrec.or.comp (Primrec.not.comp hu) hw).to₂).to₂

theorem compilation {P : Sensor} (hp : Primrec₂ P) :
    Primrec₂ (table P) ∧ (secure P ↔ stops (table P)) ∧
    ∀ a, holds P a → passes (table P) a :=
  ⟨ptable hp,normal (computes P),fun _ => inherited (computes P)⟩

end Erdos332.Quota.Law.Fixed.Inspection

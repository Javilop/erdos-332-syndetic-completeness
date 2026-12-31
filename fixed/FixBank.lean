import FixFold

/-! Primitive recursion for the whole predetermined schedule of samples. -/
namespace Erdos332.Quota.Law.Fixed
open Primrec
set_option autoImplicit false

theorem pstrip : Primrec₂ (fun (p : ℕ × ℕ × ℕ) (k : ℕ) => strip p.1 k p.2.1 p.2.2) := by
  let turn (p : ℕ × ℕ × ℕ) := sites p.1 p.2.1 (left p.2.2)
  have ht : Primrec turn :=
    psites.comp (pair fst (pair (fst.comp snd) (pleft.comp (snd.comp snd))))
  let nextP (p : ℕ × ℕ × ℕ) := (p.1+1,after p.2.1 (turn p),right p.2.2)
  have hn : Primrec nextP :=
    pair (succ.comp fst) (pair (pafter.comp (fst.comp snd) ht) (pright.comp (snd.comp snd)))
  exact loops _ hn ht (fun _ => rfl) (fun _ _ => rfl)

theorem pblock : Primrec (fun p : (ℕ × ℕ) × ℕ × ℕ => block p.1.1 p.1.2 p.2.1 p.2.2) := by
  have ht : Primrec (fun p : (ℕ × ℕ) × ℕ × ℕ => sites 0 p.2.1 (left p.2.2)) :=
    psites.comp (pair (const 0) (pair (fst.comp snd) (pleft.comp (snd.comp snd))))
  exact list_append.comp ht <|
    pstrip.comp (pair (fst.comp fst)
      (pair (pafter.comp (fst.comp snd) ht) (pright.comp (snd.comp snd)))) (snd.comp fst)

theorem pcell : Primrec₂ (fun (p : (ℕ × ℕ) × ℕ × ℕ) (t : ℕ) =>
    cell p.1.1 p.1.2 t p.2.1 p.2.2) := by
  let turn (p : (ℕ × ℕ) × ℕ × ℕ) := block p.1.1 p.1.2 p.2.1 (left p.2.2)
  have ht : Primrec turn :=
    pblock.comp (pair fst (pair (fst.comp snd) (pleft.comp (snd.comp snd))))
  let nextP (p : (ℕ × ℕ) × ℕ × ℕ) := (p.1,after p.2.1 (turn p),right p.2.2)
  have hn : Primrec nextP :=
    pair fst (pair (pafter.comp (fst.comp snd) ht) (pright.comp (snd.comp snd)))
  exact loops _ hn ht (fun _ => rfl) (fun _ _ => rfl)

theorem ppack : Primrec₂ (fun (p : ℕ × ℕ × ℕ) (l : List ℕ) =>
    pack p.1 l p.2.1 p.2.2) := by
  let turn (p : ℕ × ℕ × ℕ) (i : ℕ) := cell (source i) (span i) p.1 p.2.1 (left p.2.2)
  have ht : Primrec₂ turn :=
    to₂ <| pcell.comp (pair
      (pair (succ.comp (pleft.comp snd)) (succ.comp (pright.comp snd)))
      (pair (fst.comp (snd.comp fst)) (pleft.comp (snd.comp (snd.comp fst)))))
      (fst.comp fst)
  let nextP (p : ℕ × ℕ × ℕ) (i : ℕ) := (p.1,after p.2.1 (turn p i),right p.2.2)
  have hn : Primrec₂ nextP :=
    to₂ <| pair (fst.comp fst) (pair (pafter.comp (fst.comp (snd.comp fst)) (ht.comp fst snd))
      (pright.comp (snd.comp (snd.comp fst))))
  have hg : Primrec₂ (fun p i => [turn p i]) :=
    to₂ <| list_cons.comp (ht.comp fst snd) (const [])
  exact collect _ hn hg (fun _ => rfl) (fun _ _ _ => rfl)

theorem pbank : Primrec₂ bank :=
  (ppack.comp (pair fst (pair fst snd)) (list_range.comp fst)).to₂

theorem pseen : Primrec₂ seen :=
  to₂ <| option_isSome.comp <| Nat.Partrec.Code.primrec_evaln.comp <|
    pair (pair snd ((Primrec.ofNat Nat.Partrec.Code).comp fst)) (const 0)

theorem pping : Primrec₂ ping :=
  to₂ <| Primrec.and.comp (pseen.comp fst (succ.comp snd))
    (Primrec.not.comp (pseen.comp fst snd))

theorem pfired : Primrec fired :=
  Primrec.and.comp (Primrec.and.comp
    (nat_lt.decide.comp (pright.comp pleft) (pleft.comp pleft))
    (pping.comp (pright.comp pleft) (pleft.comp pright)))
    (nat_le.decide.comp (pright.comp pright) (pleft.comp pright))

theorem prank : Primrec rank :=
  ite (Primrec.eq.comp pfired (const true)) (pleft.comp pleft) succ

theorem pvalue : Primrec value :=
  ite (Primrec.eq.comp pfired (const true)) (pright.comp pright) (const 0)

theorem prow : Primrec row := pbank.comp prank pvalue

end Erdos332.Quota.Law.Fixed

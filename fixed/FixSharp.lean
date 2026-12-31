import FixAlarm

/-! No countable uniform family of sound fixed increasing finite events
covers even the co-enumerable inputs with every difference recurrent. -/
namespace Erdos332.Quota.Law.Fixed
open Computable
set_option autoImplicit false

abbrev Key := ℕ × ℕ × List ℕ × ℕ

theorem pextend : Primrec (fun q : List ℕ × ℕ × ℕ => extend q.1 q.2.1 q.2.2) := by
  open Primrec in
    exact list_append.comp fst <| list_cons.comp (snd.comp snd) <|
      list_cons.comp (nat_add.comp (snd.comp snd) (pgap.comp (fst.comp snd))) (Primrec.const [])

theorem crefuse {b : Readout} {g : ℕ → ℕ} (hc : Computable b) (hg : Computable g) :
    Computable (refuse b g) := by
  have hp : Computable (fun q : Key => observer q.1) :=
    (pleft.comp pleft).to_comp.comp fst
  have hn : Computable (fun q : Key => checkDate q.1) :=
    (pright.comp pleft).to_comp.comp fst
  have hj : Computable (fun q : Key => q.2.1) := fst.comp snd
  have hl : Computable (fun q : Key => q.2.2.1) := fst.comp (snd.comp snd)
  have hx : Computable (fun q : Key => q.2.2.2) := snd.comp (snd.comp snd)
  have he := pextend.to_comp.comp (pair hl (pair hj hx))
  have hm : Computable (fun q : Key => floorAt g q.2.1 q.2.2.1) :=
    Primrec.nat_add.to_comp.comp
      (Primrec.nat_add.to_comp.comp (pafter.to_comp.comp (const 0) hl) hj) (hg.comp hj)
  exact Primrec.or.to_comp.comp (Primrec.nat_lt.decide.to_comp.comp hx hm)
    (Primrec.and.to_comp.comp (Primrec.and.to_comp.comp
      (Primrec.nat_le.decide.to_comp.comp hp hj) (hc.comp (pair hp (pair hn he))))
      (Primrec.not.to_comp.comp (hc.comp (pair hp (pair hn hl)))))

def negativeExample (R : Rule) (g : ℕ → ℕ) (A : Set ℕ) :=
  REPred (fun n => n ∉ A) ∧ D_A A = Set.univ ∧ (∀ p, ∃ N, ∀ n ≥ N, ¬R p n A) ∧
  ∃ x, A = harvest x ∧ ∀ j, floorAt g j (footprint x j) ≤ x j

theorem co_re_obstruction {R : Rule} (hm : upward R) (hl : localRule R)
    (hs : reliable R) (he : effective R) {g : ℕ → ℕ} (hg : Computable g) :
    ∃ A : Set ℕ, negativeExample R g A := by
  obtain ⟨b,hc,hb⟩ := he
  obtain ⟨x,hx⟩ := converges (calm_refuse hm hl hs hb g)
  exact ⟨harvest x,negative (crefuse hc hg) hx,harvest_full hx,defeats hl hm hs hb hx,
    x,rfl,spacing hb hx⟩

end Erdos332.Quota.Law.Fixed

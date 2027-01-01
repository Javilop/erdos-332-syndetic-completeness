import BarClosed

namespace Erdos332.Quota.Law.Fixed.Inspection
set_option autoImplicit false

/-! The quantitative version of the normal form has a single
computable clock and only asks for one threshold. -/
open Computable

def explicit (a : Tape) (i : ℕ) (g : ℕ → ℕ) :=
  ∀ t, success a [(i,t)] (g t)

theorem one (a : Tape) (i t b : ℕ) : success a [(i,t)] b ↔
    ∃ c ≤ b, covers (contains (snapshot a b)) (i,t) c := by simp [success]

theorem endpoint {P : Sensor} {i : ℕ} (hp : Primrec₂ P)
    (hu : ∀ a, holds P a → exactWidth (points a) (i+1)) :
    ∃ g : ℕ → ℕ, Computable g ∧ ∀ a, holds P a → explicit a i g := by
  let R (t b : ℕ) := table P [(i,t)] b = true
  have H (t : ℕ) : ∃ b, R t b := by
    obtain ⟨b,hb⟩ := (batch_exact P [(i,t)]).mpr (fun a ha =>
      ⟨_,List.mem_cons_self (a := (i,t)) (l := []),(all_depths a i).mp (hu a ha) t⟩)
    exact ⟨b,(computes P _ _).mpr hb⟩
  have hp' : Primrec (fun p : ℕ × ℕ => table P [(i,p.1)] p.2) := by
    open Primrec in
      exact (ptable hp).comp (list_cons.comp
        (Primrec.pair (Primrec.const i) Primrec.fst) (Primrec.const [])) Primrec.snd
  have hr : ComputablePred (fun p : ℕ × ℕ => R p.1 p.2) :=
    (Primrec.eq.comp hp' (Primrec.const true)).computablePred
  refine ⟨_,Computable.find (P := R) hr H,fun a ha t => ?_⟩
  exact inherited (computes P) ha _ _ (Nat.find_spec (H t))

theorem explicit_width {a : Tape} {i : ℕ} {g : ℕ → ℕ} (h : explicit a i g) :
    exactWidth (points a) (i+1) := by
  apply (all_depths ..).mpr
  intro t
  obtain ⟨c,_,hc⟩ := (one ..).mp (h t)
  exact ⟨c,now hc⟩

theorem explicit_lower {a : Tape} {i : ℕ} {g : ℕ → ℕ}
    (hg : Computable g) (h : explicit a i g) : lower a (i+1) := by
  obtain ⟨k,hk⟩ := dominates hg
  refine ⟨k,fun t ht => ?_⟩
  obtain ⟨c,hc,hw⟩ := (one ..).mp (h t)
  exact ⟨c,hk t ht c hc,now hw⟩

def due (i : ℕ) (g : ℕ → ℕ) (n : ℕ) (u : List ℕ) :=
  decide (n < g (left n)) ||
    inspect (snapshot (contains u) (g (left n))) [(i,left n)] (g (left n))

theorem cdue (i : ℕ) {g : ℕ → ℕ} (hg : Computable g) : Computable₂ (due i g) := by
  have hl := pleft.to_comp.comp (fst (β := List ℕ))
  have hm := hg.comp hl
  have hs := psnapshot.to_comp.comp snd hm
  have hq := Primrec.list_cons.to_comp.comp (pair (const i) hl) (const [])
  exact to₂ <| Primrec.or.to_comp.comp (Primrec.nat_lt.decide.to_comp.comp fst hm)
    (pinspect.to_comp.comp (pair hs (pair hq hm)))

theorem due_iff (i : ℕ) (g : ℕ → ℕ) (a : Tape) :
    holds (due i g) a ↔ explicit a i g := by
  constructor
  · intro h t
    let n := Nat.pair t (g t)
    have hl : left n = t := (digits ..).1
    have hu : g t ≤ n := (digits t (g t)).2 ▸ (show right n ≤ n from Nat.unpair_right_le n)
    have hh := h n
    simpa only [due,hl,subtape a hu,decide_eq_false (not_lt.mpr hu),Bool.false_or,
      inspection] using hh
  intro h n
  by_cases hn : n < g (left n)
  · simp [due,hn]
  simp only [due,decide_eq_false hn,Bool.false_or,subtape a (le_of_not_gt hn),inspection]
  exact h _

end Erdos332.Quota.Law.Fixed.Inspection

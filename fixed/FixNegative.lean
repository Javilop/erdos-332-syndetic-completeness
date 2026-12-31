import FixGrid

/-! Any computable alarm with finite-injury convergence yields
a co-enumerable set of pairs. -/
namespace Erdos332.Quota.Law.Fixed
open Computable
set_option autoImplicit false

def contains (l : List ℕ) (n : ℕ) := l.any (fun u => decide (n = u))
theorem pcontains : Primrec₂ contains := by
  open Primrec in
    exact to₂ <| list_any fst ((Primrec.eq.decide.comp (snd.comp fst) snd).to₂)

theorem contains_mem (l : List ℕ) (n : ℕ) : contains l n = true ↔ n ∈ asSet l := by
  simp [contains,asSet,List.any_eq_true]

theorem re_search {p : ℕ → ℕ → Bool} (hp : Computable₂ p) :
    REPred (fun n => ∃ j, p n j = true) := by
  apply (Partrec.rfind hp.partrec₂).dom_re.of_eq
  intro n
  simp [Nat.rfind_dom,Part.mem_some_iff]

variable {x : ℕ → ℕ} {a : Alarm}

theorem cpath (ha : Computable a) : Computable₂ (path a) := by
  have hh : Computable (fun p : ℕ × ℕ => table a (p.2+1) p.1) :=
    (ctable ha).comp (Primrec.succ.to_comp.comp snd) fst
  change Computable (fun p : ℕ × ℕ => path a p.1 p.2)
  exact (pgetSite.to_comp.comp hh snd).of_eq fun p => read_table a p.1 (Nat.lt_succ_self _)

theorem cabsent (ha : Computable a) : Computable₂ (absent a) := by
  have hn : Computable (fun p : ℕ × ℕ => p.1+1) := Primrec.succ.to_comp.comp fst
  have hh : Computable (fun p : ℕ × ℕ => table a (p.1+1) (p.2+p.1)) :=
    (ctable ha).comp hn (Primrec.nat_add.to_comp.comp snd fst)
  have hc := pfoot.to_comp.comp hh hn
  change Computable (fun p : ℕ × ℕ => absent a p.1 p.2)
  apply (Primrec.not.to_comp.comp (pcontains.to_comp.comp hc fst)).of_eq
  intro p
  have he : ∀ j < p.1+1, getSite (table a (p.1+1) (p.2+p.1)) j = path a (p.2+p.1) j :=
    fun _ hj => read_table a _ hj
  rw [footprint_eq he]
  rfl

theorem negative (ha : Computable a) (h : finalState a x) :
    REPred (fun n => n ∉ harvest x) :=
  (re_search (cabsent ha)).of_eq fun n => (deletion h n).symm

end Erdos332.Quota.Law.Fixed

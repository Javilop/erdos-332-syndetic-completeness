import FixLimit

/-! Compute any requested stage by advancing an adequately long finite
table. There is no oracle in the enumeration of the complement. -/
namespace Erdos332.Quota.Law.Fixed
open Computable
set_option autoImplicit false

variable {X Y : Type} [Primcodable X] [Primcodable Y]

theorem range_map {n : X → ℕ} {f : X → ℕ → Y} (hn : Computable n) (hf : Computable₂ f) :
    Computable (fun x => (List.range (n x)).map (f x)) := by
  let step (x : X) (p : ℕ × List Y) := p.2 ++ [f x p.1]
  have hs : Computable₂ step :=
    to₂ <| list_concat.comp (snd.comp snd) (hf.comp fst (fst.comp snd))
  apply (nat_rec hn (const []) hs).of_eq
  intro x
  generalize n x = k
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [List.range_succ,List.map_append,List.map_cons,List.map_nil]
    change _ ++ [f x k] = _
    rw [ih]

def getSite (l : List ℕ) (i : ℕ) := l.getD i 0
theorem pgetSite : Primrec₂ getSite := Primrec.list_getD 0
theorem pgap : Primrec gap := Primrec.succ.comp pleft
theorem pfoot : Primrec₂ (fun l i => footprint (getSite l) i) := by
  have hc : Primrec₂ (fun z : List ℕ × ℕ => fun j => getSite z.1 j) :=
    (pgetSite.comp (Primrec.fst.comp Primrec.fst) Primrec.snd).to₂
  open Primrec in
    exact to₂ <| list_flatMap (list_range.comp snd) <| to₂ <|
      list_cons.comp (hc.comp fst snd)
        (list_cons.comp (nat_add.comp (hc.comp fst snd) (pgap.comp snd)) (Primrec.const []))

variable {a : Alarm}

theorem cstep (ha : Computable a) :
    Computable₂ (fun p : ℕ × List ℕ => fun i => move a (getSite p.2) p.1 i) := by
  have hg : Computable (fun p : (ℕ × List ℕ) × ℕ => getSite p.1.2 p.2) :=
    pgetSite.to_comp.comp (snd.comp fst) snd
  have hb : Computable (fun p : (ℕ × List ℕ) × ℕ => footprint (getSite p.1.2) p.2) :=
    pfoot.to_comp.comp (snd.comp fst) snd
  exact to₂ <| Computable.cond (ha.comp (pair (fst.comp fst) (pair snd (pair hb hg))))
    (Primrec.succ.to_comp.comp (Primrec.nat_add.to_comp.comp hg (fst.comp fst))) hg

def table (a : Alarm) (k s : ℕ) := (List.range k).map (path a s)

theorem read_table (a : Alarm) (s : ℕ) {k i : ℕ} (hi : i < k) :
    getSite (table a k s) i = path a s i := by
  simp [getSite,table,List.getD_eq_getElem?_getD,List.getElem?_range hi]

theorem next_table (a : Alarm) (k s : ℕ) :
    (List.range k).map (move a (getSite (table a k s)) s) = table a k (s+1) := by
  apply List.map_congr_left
  intro i hi
  have hi' := List.mem_range.mp hi
  have he : ∀ j < i, getSite (table a k s) j = path a s j :=
    fun _ hj => read_table a s (hj.trans hi')
  simp only [move,path,footprint_eq he,read_table a s hi']

theorem ctable (ha : Computable a) : Computable₂ (table a) := by
  let step (x : ℕ × ℕ) (p : ℕ × List ℕ) :=
    (List.range x.1).map (move a (getSite p.2) p.1)
  have hc : Computable₂ step :=
    to₂ <| range_map (fst.comp fst) (((cstep ha).comp (snd.comp fst) snd).to₂)
  change Computable (fun p : ℕ × ℕ => table a p.1 p.2)
  apply (nat_rec snd (Primrec.list_range.to_comp.comp fst) hc).of_eq
  rintro ⟨k,s⟩
  change Nat.rec (motive := fun _ => List ℕ) (List.range k)
    (fun t l => (List.range k).map (move a (getSite l) t)) s = table a k s
  induction s with
  | zero => simp [table,path]
  | succ s ih =>
    change (List.range k).map (move a (getSite _) s) = _
    rw [ih,next_table]

end Erdos332.Quota.Law.Fixed

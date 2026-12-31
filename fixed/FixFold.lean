import FixBound

/-! Primitive recursion for append-only computations, with a finite state
value at each step. The list accumulated so far is not read back. -/
namespace Erdos332.Quota.Law.Fixed
open Primrec
set_option autoImplicit false

variable {X J Y : Type} [Primcodable X] [Primcodable J] [Primcodable Y]

def advanceWith (u : X → J → X) (v : X → J → List Y) (a : X × List Y) (i : J) :=
  (u a.1 i, a.2 ++ v a.1 i)

theorem collect (w : X → List J → List Y) {u : X → J → X} {v : X → J → List Y}
    (hu : Primrec₂ u) (hv : Primrec₂ v)
    (hz : ∀ x, w x [] = [])
    (hs : ∀ x i l, w x (i :: l) = v x i ++ w (u x i) l) :
    Primrec₂ w := by
  have he (l : List J) (x : X) (a : List Y) :
      (l.foldl (advanceWith u v) (x,a)).2 = a ++ w x l := by
    induction l generalizing x a with
    | nil => simp [hz]
    | cons i l ih =>
      rw [List.foldl_cons,advanceWith,ih,hs]
      simp
  have hf : Primrec₂ (advanceWith u v) :=
    to₂ <| pair (hu.comp (fst.comp fst) snd)
      (list_append.comp (snd.comp fst) (hv.comp (fst.comp fst) snd))
  have hg : Primrec (fun q : X × List J => (q.2.foldl (advanceWith u v) (q.1,[])).2) :=
    snd.comp (list_foldl (h := fun _ p => advanceWith u v p.1 p.2)
      snd (pair fst (const [])) (to₂ (hf.comp (fst.comp snd) (snd.comp snd))))
  exact hg.to₂.of_eq (fun x l => by simpa using he l x [])

theorem loops (w : X → ℕ → List Y) {u : X → X} {v : X → List Y}
    (hu : Primrec u) (hv : Primrec v)
    (hz : ∀ x, w x 0 = [])
    (hs : ∀ x i, w x (i+1) = v x ++ w (u x) i) : Primrec₂ w := by
  have h : Primrec₂ (fun x (l : List ℕ) => w x l.length) :=
    collect _ (hu.comp (fst (β := ℕ))).to₂ (hv.comp fst).to₂ hz (fun x _ l => hs x l.length)
  exact (h.comp fst (list_range.comp snd)).to₂.of_eq (fun x n => by simp)

theorem pleft : Primrec left := fst.comp unpair
theorem pright : Primrec right := snd.comp unpair

theorem pafter : Primrec₂ after :=
  (succ.comp (list_foldl (h := fun _ p => max p.1 p.2) snd fst
    (to₂ (nat_max.comp (fst.comp snd) (snd.comp snd))))).to₂

theorem psites : Primrec (fun p : ℕ × ℕ × ℕ => sites p.1 p.2.1 p.2.2) := by
  have hx : Primrec (fun p : ℕ × ℕ × ℕ => p.2.1 + left p.2.2) :=
    nat_add.comp (fst.comp snd) (pleft.comp (snd.comp snd))
  have hd : Primrec (fun p : ℕ × ℕ × ℕ =>
      if p.1 = 0 then right p.2.2 + 1 else p.1) :=
    ite (Primrec.eq.comp fst (const 0)) (succ.comp (pright.comp (snd.comp snd))) fst
  exact list_cons.comp hx (list_cons.comp (nat_add.comp hx hd) (const []))

end Erdos332.Quota.Law.Fixed

import FixApprox

/-! For a semidecision program and a target, a finite search may stop
on any successful panel at the required depth. -/
namespace Erdos332.Quota.Law.Fixed
open Primrec
open Nat.Partrec (Code)
set_option autoImplicit false

theorem papprox (q : Code) : Primrec₂ (approx q) :=
  to₂ <| option_isSome.comp <| Nat.Partrec.Code.primrec_evaln.comp <|
    pair (pair fst (const q)) snd

variable {X : Type} [Primcodable X] {u : X → Tape}

theorem pcount (hu : Primrec₂ u) : Primrec₂ (fun x c => count (u x) c) := by
  let v (p : X × Cell) (i : ℕ) := bit (u p.1) i
  have hv : Primrec₂ v :=
    to₂ <| ite (Primrec.eq.comp (hu.comp (fst.comp fst) snd) (const true)) (const 1) (const 0)
  have he (x : X) (c : Cell) : (c.map (v (x,c))).sum = count (u x) c := by
    change (c.map (bit (u x))).sum = _
    induction c with
    | nil => rfl
    | cons i l ih => simp only [List.map_cons,List.sum_cons,ih,count]
  exact (list_sum (list_map snd hv)).to₂.of_eq he

theorem ptest (hu : Primrec₂ u) (m : ℕ) : Primrec₂ (fun x R => test (u x) m R) := by
  let v (p : X × Panel) (s : Cell) :=
    decide ((m+1)*s.length ≤ 2*price m*count (u p.1) s)
  have hv : Primrec₂ v :=
    to₂ <| nat_le.decide.comp
      (nat_mul.comp (const (m+1)) (list_length.comp snd))
      (nat_mul.comp (const (2*price m)) ((pcount hu).comp (fst.comp fst) snd))
  exact (list_all snd hv).to₂

def attempt (q : Code) (m K e j : ℕ) : Bool :=
  test (approx q (left j)) m (bank (e+K+1) (right j))

theorem pattempt (q : Code) (m K : ℕ) : Primrec₂ (attempt q m K) :=
  to₂ <| (ptest (papprox q) m).comp (pleft.comp snd)
    (pbank.comp (succ.comp (nat_add.comp fst (const K))) (pright.comp snd))

variable {q : Code} {A : Set ℕ} {m : ℕ}

theorem completes (hq : lists q A) (ha : target A m) (K e : ℕ) :
    ∃ j, attempt q m K e j = true := by
  obtain ⟨c,hc⟩ := available (tape_reads _) ha (e+K+1)
  obtain ⟨s,hs⟩ := (at_stage hq).mp hc
  refine ⟨Nat.pair s c,?_⟩
  rwa [attempt,(digits ..).1,(digits ..).2]

theorem bound (hq : lists q A) (ha : target A m) :
    ∃ f : ℕ → ℕ, Computable f ∧ ∀ t, wins (tape A) m (bank (t+1) (f t)) := by
  have hr : ComputablePred (fun p : ℕ × ℕ => attempt q m 0 p.1 p.2 = true) :=
    (Primrec.eq.comp ((pattempt q m 0).comp fst snd) (const true)).computablePred
  have hs := completes hq ha 0
  have ht := Computable.find (P := fun e j => attempt q m 0 e j = true) hr hs
  refine ⟨_,pright.to_comp.comp ht,fun t => (at_stage hq).mpr ⟨left (Nat.find (hs t)),?_⟩⟩
  exact Nat.find_spec (hs t)

end Erdos332.Quota.Law.Fixed

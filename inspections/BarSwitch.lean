import BarImage

namespace Erdos332.Quota.Law.Fixed.Inspection
set_option autoImplicit false

/-! A single primitive recursive, prefix-refutable hypothesis.
It covers all switch streams without information about future switches. -/
open Primrec

theorem height_eq {b d : Tape} {j : ℕ} (h : ∀ i < j, b i = d i) :
    height b j = height d j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [tick,tick d,ih (fun _ hx => h _ (by omega)),h _ (by omega)]

theorem causal_reach : causal reach := by
  intro b d j h
  rw [reach,reach,h _ le_rfl,height_eq (j := j) (fun i hi => h i (by omega))]

theorem pheight : Primrec₂ (fun l n => height (contains l) n) := by
  let f (l : List ℕ) (p : ℕ × ℕ) := p.2 + if contains l p.1 then 1 else 0
  have hf : Primrec₂ f :=
    to₂ <| nat_add.comp (snd.comp snd) (ite
      (Primrec.eq.comp (pcontains.comp fst (fst.comp snd)) (const true)) (const 1) (const 0))
  exact nat_rec (const 0) hf

theorem preach : Primrec₂ (fun l n => reach (contains l) n) :=
  to₂ <| ite (Primrec.eq.comp (pcontains.comp fst snd) (const true))
    (pgap.comp (pheight.comp fst snd))
    (nat_mul.comp (nat_add.comp (pheight.comp fst snd) (const 2)) (pgap.comp snd))

theorem lanes_iff (a : Tape) : lanes a ↔ containsPath reach a := by
  constructor
  · rintro ⟨b,hb⟩
    exact ⟨b,fun i => ⟨hb ⟨i,Or.inl rfl⟩,hb ⟨i,Or.inr rfl⟩⟩⟩
  rintro ⟨b,hb⟩
  refine ⟨b,?_⟩
  rintro _ ⟨i,rfl|rfl⟩
  · exact (hb i).1
  exact (hb i).2

def switchPlan := table (monitor reach)

theorem switch_total : Primrec₂ switchPlan ∧ stops switchPlan ∧
    ∀ a, lanes a → passes switchPlan a := by
  have h := computes (monitor reach)
  refine ⟨ptable (pmonitor preach),(normal h).mp ?_,?_⟩
  · intro a ha
    exact lanes_safe ((lanes_iff a).mpr ((monitor_ok causal_reach _).mp ha))
  intro a ha
  exact inherited h ((monitor_ok causal_reach _).mpr ((lanes_iff a).mp ha))

theorem accepts_all (b : Tape) :
    passes switchPlan (tape (traceSet b)) :=
  switch_total.2.2 _ ⟨b,by rw [points_tape]⟩

theorem switch_answer (b : Tape) : erdos_332.answer (traceSet b) :=
  ⟨switchPlan,switch_total.1,switch_total.2.1,accepts_all b⟩

end Erdos332.Quota.Law.Fixed.Inspection

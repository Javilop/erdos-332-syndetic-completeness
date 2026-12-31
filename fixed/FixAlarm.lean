import FixNegative

/-! A uniformly computable rule need only be computable on finite inputs.
At each stage check one possible new success against the previous prefix.
Each test/date is visited at arbitrarily late stages. -/
namespace Erdos332.Quota.Law.Fixed
set_option autoImplicit false

abbrev Readout := ℕ × ℕ × List ℕ → Bool
def realizes (b : Readout) (R : Rule) :=
  ∀ p n l, b (p,n,l) = true ↔ R p n (asSet l)
def effective (R : Rule) := ∃ b : Readout, Computable b ∧ realizes b R
def floorAt (g : ℕ → ℕ) (j : ℕ) (l : List ℕ) := after 0 l + j + g j
def observer (s : ℕ) := left (left s)
def checkDate (s : ℕ) := right (left s)
def refuse (b : Readout) (g : ℕ → ℕ) : Alarm := fun q =>
  let s := q.1
  let j := q.2.1
  let l := q.2.2.1
  let x := q.2.2.2
  decide (x < floorAt g j l) ||
    (decide (observer s ≤ j) && b (observer s,checkDate s,extend l j x) &&
      !(b (observer s,checkDate s,l)))

variable {R : Rule} {b : Readout} {g : ℕ → ℕ}

theorem refuse_iff (hb : realizes b R) (s j : ℕ) (l : List ℕ) (x : ℕ) :
    refuse b g (s,j,l,x) = true ↔ x < floorAt g j l ∨
      observer s ≤ j ∧ R (observer s) (checkDate s) (plus (asSet l) x (gap j)) ∧
        ¬R (observer s) (checkDate s) (asSet l) := by
  unfold realizes at hb
  simp only [refuse,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true',
    Bool.eq_false_iff,ne_eq,hb,as_extend,and_assoc]

theorem far (hm : upward R) (hl : localRule R) (hs : reliable R)
    (j : ℕ) (l : List ℕ) :
    ∃ B, ∀ x ≥ B, ∀ p ≤ j, ∀ n, R p n (plus (asSet l) x (gap j)) → R p n (asSet l) := by
  obtain ⟨C,hC⟩ := late_batch hm hs (List.finite_toSet l) (gap j) (j+1)
  obtain ⟨U,hU⟩ := finite_readings hl (j+1) C
  refine ⟨C+U,?_⟩
  intro x hx p hp n hn
  have hn' : n < C := lt_of_not_ge (fun h => hC n h p (by omega) x (by omega) hn)
  refine (hU p (by omega) n hn' _ _ ?_).mp hn
  intro y hy
  exact ⟨fun h => Or.resolve_right h (by omega),fun h => Or.inl h⟩

theorem calm_refuse (hm : upward R) (hl : localRule R) (hs : reliable R)
    (hb : realizes b R) (g : ℕ → ℕ) : calm (refuse b g) := by
  intro j l
  obtain ⟨B,hB⟩ := far hm hl hs j l
  refine ⟨B+floorAt g j l,fun x hx s => Bool.eq_false_iff.mpr fun h => ?_⟩
  rcases (refuse_iff hb ..).mp h with hg|⟨hp,hn,hN⟩
  · omega
  exact hN (hB x (by omega) _ hp _ hn)

variable {x : ℕ → ℕ}

theorem spacing (hb : realizes b R) (h : finalState (refuse b g) x) (j : ℕ) :
    floorAt g j (footprint x j) ≤ x j := by
  obtain ⟨S,hS⟩ := silence h j
  apply le_of_not_gt
  intro hh
  have hh' := (refuse_iff hb (g := g) S j (footprint x j) (x j)).mpr (Or.inl hh)
  simp [hS S le_rfl] at hh'

theorem no_gain (hb : realizes b R) (h : finalState (refuse b g) x)
    (p n j : ℕ) (hp : p ≤ j) (hr : R p n (roots x (j+1)).val) :
    R p n (roots x j).val := by
  rw [root_step x j] at hr
  obtain ⟨S,hS⟩ := silence h j
  let s := Nat.pair (Nat.pair p n) S
  have ho : observer s = p := by simp only [observer,s,(digits ..).1]
  have hd : checkDate s = n := by simp only [checkDate,s,(digits ..).1,(digits ..).2]
  by_contra hn
  have ht := hS s (Nat.right_le_pair _ _)
  have hn' : refuse b g (s,j,footprint x j,x j) = true := by
    rw [refuse_iff hb,ho,hd]
    exact Or.inr ⟨hp,hr,hn⟩
  simp [ht] at hn'

theorem defeats (hl : localRule R) (hm : upward R) (hs : reliable R)
    (hb : realizes b R) (h : finalState (refuse b g) x) :
    ∀ p, ∃ N, ∀ n ≥ N, ¬R p n (harvest x) := by
  intro p
  obtain ⟨C,hC⟩ := late_pair hm hs (roots x p).property p 1
  refine ⟨C,?_⟩
  intro n hn hr
  obtain ⟨j,hj,hj'⟩ := union_local hl (roots x) (root_mono x) hr p
  have hh : R p n (roots x p).val := by
    induction j,hj using Nat.le_induction with
    | base => exact hj'
    | succ i hi ih => exact ih (no_gain hb h p n i hi hj')
  exact hC n hn C le_rfl (hm p n (fun _ hx => Or.inl hx) hh)

end Erdos332.Quota.Law.Fixed

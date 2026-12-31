import LawPaths

/-! Inspect one interval whose exit state has a return route to its
entrance. The finite predicate obtained this way is monotone. -/
namespace Erdos332.Quota.Law
set_option autoImplicit false

variable {Q : Type} {M : Machine Q} {p : ℕ} {A : Set ℕ}
    {t : ℕ → ℕ} {L : Q → Q → Prop}

def mark (M : Machine Q) (p : ℕ) (A : Set ℕ) (a b : ℕ) (x y : Q) : Prop :=
  ∃ f, travels M f a b ∧ f a = x ∧ f b = y ∧
    ∃ n, a ≤ n ∧ n < b ∧ visit M p A f n

def cycleRule (M : Machine Q) (t : ℕ → ℕ) (L : Q → Q → Prop) : Rule :=
  fun p i A => ∃ c : Q × Q, L c.2 c.1 ∧ mark M p A (t i) (t (i+1)) c.1 c.2

theorem cycle_up : upward (cycleRule M t L) := by
  rintro p i A B h ⟨c,hc,f,hf,hx,hy,n,hl,hr,hv⟩
  exact ⟨c,hc,f,hf,hx,hy,n,hl,hr,M.up (f n) (f (n+1)) p n h hv⟩

theorem cycle_local [Finite Q] : localRule (cycleRule M t L) := by
  classical
  intro p i
  choose len h using fun (w : (Q × Q) × ℕ) => M.loc w.1.1 w.1.2 p w.2
  obtain ⟨U,hU⟩ := (((Set.finite_univ (α := Q × Q)).prod
    (Set.finite_Iic (t (i+1)))).image len).bddAbove
  have preserve (A B : Set ℕ) (he : ∀ x < U, x ∈ A ↔ x ∈ B) :
      cycleRule M t L p i A → cycleRule M t L p i B := by
    rintro ⟨c,hc,f,hf,hx,hy,n,hl,hr,hv⟩
    refine ⟨c,hc,f,hf,hx,hy,n,hl,hr,?_⟩
    let w := ((f n,f (n+1)),n)
    have hw : len w ≤ U := hU ⟨w,⟨Set.mem_univ _,hr.le⟩,rfl⟩
    exact (h w A B (fun x hx' => he x (lt_of_lt_of_le hx' hw))).mp hv
  exact ⟨U,fun A B he => ⟨preserve A B he,preserve B A (fun x hh => (he x hh).symm)⟩⟩

theorem extend_mark {a b d : ℕ} {x y : Q} (h : mark M p A a b x y)
    (hb : b < d) (hl : link M b d y x) : mark M p A a d x x := by
  obtain ⟨f,hf,hx,hy,n,h1,h2,h3⟩ := h
  obtain ⟨g,hg,h4,h5⟩ := hl
  let w (i : ℕ) := if i ≤ b then f i else g i
  have front (i : ℕ) (hi : i ≤ b) : w i = f i := ite_eq_left hi
  have back (i : ℕ) (hi : b ≤ i) : w i = g i := by
    rcases eq_or_lt_of_le hi with rfl|hs
    · exact (front _ le_rfl).trans (hy.trans h4.symm)
    exact ite_eq_right (not_le_of_gt hs)
  refine ⟨w,?_,(front a (by omega)).trans hx,(back d hb.le).trans h5,n,h1,by omega,?_⟩
  · intro j hj hj'
    rcases lt_or_ge j b with hjb|hjb
    · rw [front _ hjb.le,front _ hjb]
      exact hf j hj hjb
    rw [back _ hjb,back _ (by omega)]
    exact hg j hjb hj'
  unfold visit
  rw [front _ h2.le,front _ h2]
  exact h3

theorem spaced {P : ℕ → Prop} (h : often P) :
    ∃ u : ℕ → ℕ, (∀ i, u i + 1 < u (i+1)) ∧ ∀ i, P (u i) := by
  choose nextTime h1 h2 using h
  let u : ℕ → ℕ := Nat.rec (nextTime 0) (fun _ m => nextTime (m+2))
  refine ⟨u,fun i => h1 (u i+2),?_⟩
  intro i
  cases i with
  | zero => exact h2 0
  | succ i => exact h2 (u i+2)

def regular (M : Machine Q) (t : ℕ → ℕ) (L : Q → Q → Prop) :=
  ∀ i j, i < j → link M (t i) (t j) = L

theorem pump [Finite Q] (ht : StrictMono t) (hL : regular M t L)
    (h : often fun i => cycleRule M t L p i A) : accepts M p A := by
  obtain ⟨c,hc⟩ := finite_choice (Q := Q × Q)
    (P := fun i c => L c.2 c.1 ∧ mark M p A (t i) (t (i+1)) c.1 c.2) h
  obtain ⟨u,hu,hw⟩ := spaced hc
  have hm (i : ℕ) : mark M p A (t (u i)) (t (u (i+1))) c.1 c.1 := by
    apply extend_mark (hw i).2 (ht (hu i))
    rw [hL _ _ (hu i)]
    exact (hw i).1
  unfold mark at hm
  choose w hf hx hy hv using hm
  have hg : StrictMono u := strictMono_nat_of_lt_succ fun i => by have := hu i;omega
  exact paste_path (ht.comp hg) w (fun i => (hy i).trans (hx (i+1)).symm) hf hv

end Erdos332.Quota.Law

import SelectBase332

/-! # Selecting both endpoints with growing anticipation

Use the tent from Excursions332 directly. At step i ask for any width in
(tent i, tent i + C]. Regardless of all choices, the width changes by at
most C, even on the way down. Resolve ties lexicographically. At a candidate
left endpoint inspect the public anticipation schedule only up to the
largest possible partner. This costs no modulus of divergence.
-/

noncomputable section
namespace Erdos332.Select
open Set Staircase Anticipation
open scoped Classical
set_option autoImplicit false

namespace Scan
variable {h : ℕ → ℕ} {a b : Tape} {C i l x y n : ℕ}

/-- A decision using bits through x+d is safe at all later positions,
even if the available anticipation drops suddenly. -/
def Safe (h : ℕ → ℕ) (x d : ℕ) : Prop := ∀ j, x ≤ j → j ≤ x+d → x+d ≤ j+h j

def Ready (h : ℕ → ℕ) (C : ℕ) (a : Tape) (i l x y : ℕ) : Prop :=
  l ≤ x ∧ x + tent i < y ∧ y ≤ x + (tent i+C) ∧ Safe h x (tent i+C) ∧
  x ∈ ones a ∧ y ∈ ones a

def First (h : ℕ → ℕ) (C : ℕ) (a : Tape) (i l x y : ℕ) : Prop :=
  Ready h C a i l x y ∧
  (∀ p q, Ready h C a i l p q → x ≤ p) ∧
  ∀ q, Ready h C a i l x q → y ≤ q

def Selected (h : ℕ → ℕ) (C : ℕ) (a : Tape) : ℕ → ℕ → ℕ → Prop
  | 0, x, y => First h C a 0 0 x y
  | i+1, x, y => ∃ p q, Selected h C a i p q ∧ First h C a (i+1) (q+1) x y

def mark (h : ℕ → ℕ) (C : ℕ) (a : Tape) : Tape :=
  fun n => decide (∃ i x y, Selected h C a i x y ∧ (n = x ∨ n = y))

theorem first_exists (hg : Grows h) (ha : Bound (ones a) C) (i l : ℕ) :
    ∃ x y, First h C a i l x y := by
  obtain ⟨N,hN⟩ := hg (tent i+C)
  have ex : ∃ x y, Ready h C a i l x y := by
    obtain ⟨x,y,hx,hy,h₁,h₂,h₃⟩ := Staircase.extend ha (tent i) (N+l)
    refine ⟨x,y,by omega,h₂,by omega,?_,hx,hy⟩
    intro j hj _
    have := hN j (by omega)
    omega
  let x := Nat.find ex
  have ey : ∃ y, Ready h C a i l x y := Nat.find_spec ex
  exact ⟨x,Nat.find ey,Nat.find_spec ey,fun p q hp => Nat.find_min' ex ⟨q,hp⟩,
         fun q hq => Nat.find_min' ey hq⟩

theorem first_unique {p q : ℕ} (u : First h C a i l x y) (v : First h C a i l p q) :
    x = p ∧ y = q := by
  have e := le_antisymm (u.2.1 _ _ v.1) (v.2.1 _ _ u.1)
  subst p
  exact ⟨rfl,le_antisymm (u.2.2 _ v.1) (v.2.2 _ u.1)⟩

theorem unique {p q : ℕ} (u : Selected h C a i x y) (v : Selected h C a i p q) :
    x = p ∧ y = q := by
  induction i generalizing x y p q with
  | zero => exact first_unique u v
  | succ i ih =>
    rw [Selected] at u v
    obtain ⟨r,s,h₁,g₁⟩ := u
    obtain ⟨r',s',h₂,g₂⟩ := v
    obtain ⟨_,rfl⟩ := ih h₁ h₂
    exact first_unique g₁ g₂

theorem order (u : Selected h C a i x y) : x < y := by
  cases i with
  | zero =>
    rw [Selected] at u
    exact (Nat.le_add_right _ _).trans_lt u.1.2.1
  | succ j =>
    rw [Selected] at u
    obtain ⟨_,_,_,g⟩ := u
    exact (Nat.le_add_right _ _).trans_lt g.1.2.1

/-- The schedule itself may also be supplied as a finite prefix. -/
structure Same (n : ℕ) (h g : ℕ → ℕ) (a b : Tape) : Prop where
  data : agree (n+h n+1) a b
  rate : ∀ j ≤ n+h n, h j = g j

variable {g : ℕ → ℕ}

theorem Same.symm (e : Same n h g a b) : Same n g h b a := by
  have hn := e.rate n (by omega)
  exact ⟨fun j hj => (e.data j (by omega)).symm,fun j hj => (e.rate j (by omega)).symm⟩

theorem ready_cut (hx : x ≤ n) (u : Ready h C a i l x y) :
    x+(tent i+C) ≤ n+h n := by
  by_cases hj : n ≤ x+(tent i+C)
  · exact u.2.2.2.1 n hx hj
  · omega

theorem ready_transfer (e : Same n h g a b) (hx : x ≤ n)
    (u : Ready h C a i l x y) : Ready g C b i l x y := by
  have bound := ready_cut hx u
  obtain ⟨hl,hu,hv,hs,h₁,h₂⟩ := u
  refine ⟨hl,hu,hv,?_,(e.data x (by omega)).symm.trans h₁,(e.data y (by omega)).symm.trans h₂⟩
  intro j hj hk
  rw [← e.rate j (hk.trans bound)]
  exact hs j hj hk

theorem first_transfer (e : Same n h g a b) (hx : x ≤ n)
    (u : First h C a i l x y) : First g C b i l x y := by
  refine ⟨ready_transfer e hx u.1,fun p q hp => ?_,fun q hq =>
    u.2.2 q (ready_transfer e.symm hx hq)⟩
  rcases le_total x p with h'|h'
  · exact h'
  · exact u.2.1 p q (ready_transfer e.symm (h'.trans hx) hp)

theorem transfer (e : Same n h g a b) (hx : x ≤ n)
    (u : Selected h C a i x y) : Selected g C b i x y := by
  induction i generalizing x y with
  | zero => exact first_transfer e hx u
  | succ i ih =>
    rw [Selected] at u ⊢
    obtain ⟨p,q,hp,g⟩ := u
    have := order hp
    have := g.1.1
    exact ⟨p,q,ih (by omega) hp,first_transfer e hx g⟩

theorem same_marks (e : Same n h g a b) (C : ℕ) :
    agree (n+1) (mark h C a) (mark g C b) := by
  intro k hk
  apply Bool.eq_iff_iff.mpr
  simp only [mark,decide_eq_true_eq]
  constructor
  · rintro ⟨i,x,y,hp,he⟩
    have := order hp
    exact ⟨i,x,y,transfer e (by omega) hp,he⟩
  · rintro ⟨i,x,y,hp,he⟩
    have := order hp
    exact ⟨i,x,y,transfer e.symm (by omega) hp,he⟩

theorem prefix_reads (h : ℕ → ℕ) (C : ℕ) : PrefixReads h (mark h C) :=
  fun _ _ _ e => same_marks ⟨e,fun _ _ => rfl⟩ C


theorem stages_select (hs : ∀ i, ∃ x y, Selected h C a i x y) :
    Selects a (mark h C a) C := by
  choose x y all using hs
  have after (i : ℕ) : First h C a (i+1) (y i+1) (x (i+1)) (y (i+1)) := by
    have := all (i+1)
    rw [Selected] at this
    obtain ⟨p,q,hp,hq⟩ := this
    obtain ⟨_,rfl⟩ := unique hp (all i)
    exact hq
  let starts : ℕ → ℕ
    | 0 => 0
    | i+1 => y i + 1
  have at_i (i : ℕ) : First h C a i (starts i) (x i) (y i) := by
    cases i with
    | zero => exact all 0
    | succ i => exact after i
  have bounds (i : ℕ) : x i + tent i < y i ∧ y i ≤ x i + (tent i+C) :=
    ⟨(at_i i).1.2.1,(at_i i).1.2.2.1⟩
  refine ⟨x,y,⟨⟨?_,?_⟩,?_,?_,?_⟩⟩
  · intro i
    exact ⟨(at_i i).1.2.2.2.2.1,(at_i i).1.2.2.2.2.2,order (all i),
      (after i).1.1⟩
  · intro m
    simp only [mark,decide_eq_true_eq]
    constructor
    · rintro ⟨i,u,v,hu,hv⟩
      obtain ⟨rfl,rfl⟩ := unique hu (all i)
      exact ⟨i,hv⟩
    · rintro ⟨i,hi⟩
      exact ⟨i,x i,y i,all i,hi⟩
  · intro i
    have := bounds i
    have := bounds (i+1)
    have := tent_step i
    omega
  · intro N
    refine ⟨N*N,Nat.le_mul_self N,?_⟩
    have := (bounds (N*N)).2
    rw [tent_zero] at this
    omega
  · intro B
    refine ⟨B*B+B,?_⟩
    have := (bounds (B*B+B)).1
    rw [tent_peak] at this
    exact this

theorem success (hg : Grows h) (ha : Bound (ones a) C) :
    Selects a (mark h C a) C := by
  choose p q g using first_exists hg ha
  let start : ℕ → ℕ := Nat.rec 0 fun i l => q i l+1
  let x (i : ℕ) := p i (start i)
  let y (i : ℕ) := q i (start i)
  have at_i (i : ℕ) : First h C a i (start i) (x i) (y i) := g i (start i)
  have all (i : ℕ) : Selected h C a i (x i) (y i) := by
    induction i with
    | zero => exact at_i 0
    | succ i ih => exact ⟨x i,y i,ih,at_i (i+1)⟩
  exact stages_select fun i => ⟨x i,y i,all i⟩

theorem stages_of_unbounded (ha : ∀ N, ∃ z ≥ N, mark h C a z = true) :
    ∀ i, ∃ x y, Selected h C a i x y := by
  have cutoff (i : ℕ) : ∃ M, ∀ j < i, ∀ x y, Selected h C a j x y → y < M := by
    induction i with
    | zero => exact ⟨0,fun _ hj => (Nat.not_lt_zero _ hj).elim⟩
    | succ i ih =>
      obtain ⟨M,hm⟩ := ih
      by_cases he : ∃ p q, Selected h C a i p q
      · obtain ⟨p,q,hp⟩ := he
        refine ⟨M+q+1,fun j hj x y hu => ?_⟩
        rcases (Nat.le_of_lt_succ hj).eq_or_lt with rfl|hl
        · have := unique hu hp
          omega
        · have := hm j hl x y hu
          omega
      · refine ⟨M,fun j hj x y hu => ?_⟩
        rcases (Nat.le_of_lt_succ hj).eq_or_lt with rfl|hl
        · exact (he ⟨x,y,hu⟩).elim
        · exact hm j hl x y hu
  intro i
  obtain ⟨N,hn⟩ := cutoff i
  obtain ⟨z,hz,hmark⟩ := ha N
  simp only [mark,decide_eq_true_eq] at hmark
  obtain ⟨j,x,y,hu,hxy⟩ := hmark
  have ij : i ≤ j := by
    by_contra! h
    have := hn _ h _ _ hu
    have := order hu
    omega
  suffices down : ∀ s ≥ i, (∃ p q, Selected h C a s p q) → ∃ p q, Selected h C a i p q from
    down j ij ⟨x,y,hu⟩
  intro s hi
  induction s, hi using Nat.le_induction with
  | base => exact fun g => g
  | succ s _ ih =>
    rintro ⟨p,q,t⟩
    rw [Selected] at t
    obtain ⟨u,v,f,_⟩ := t
    exact ih ⟨u,v,f⟩

end Scan

theorem known_of_grows {h : ℕ → ℕ} (hh : Grows h) (C : ℕ) : Known h C :=
  ⟨Scan.mark h C,Scan.prefix_reads h C,fun _ ha => Scan.success hh ha⟩

end Erdos332.Select

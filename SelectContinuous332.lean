import SelectPairs332

/-! # No continuous uniform choice on the cofinite domain

Even a weaker witness, an infinite sequence of selected pairs with some
finite bound on upward jumps and no return or height requirement, cannot
be chosen continuously. Each trial forbids a fixed cap by a finite prefix.
The final input realizes every signed difference infinitely often.
-/

noncomputable section
namespace Erdos332.Select
open Set Staircase Anticipation
open scoped Classical
set_option autoImplicit false

def Domain : Set Tape := {a | Cofrequent (ones a)}

/-- C bounds both the first width and each upward change. -/
def Capped (a w : Tape) (C : ℕ) : Prop :=
  ∃ x y, Trace a w x y ∧ y 0 ≤ x 0 + C ∧
    ∀ i, y (i+1) + x i ≤ x (i+1) + y i + C

variable {F : Tape → Tape}

theorem finite_decision (hc : ContinuousOn F Domain) {a : Tape} (ha : a ∈ Domain)
    (n : ℕ) : ∃ m, ∀ b ∈ Domain, agree m a b → agree n (F a) (F b) := by
  obtain ⟨U,ho,he⟩ := continuousOn_iff'.mp hc _ (cylinder_open n (F a))
  have hu : a ∈ U ∩ Domain := by
    rw [← he]
    exact ⟨fun _ _ => rfl,ha⟩
  obtain ⟨m,hm⟩ := has_prefix ho hu.1
  refine ⟨m,fun b hb hab => ?_⟩
  have hh : b ∈ U ∩ Domain := ⟨hm b hab,hb⟩
  rw [← he] at hh
  exact hh.1

/-- A late, isolated trial forces a transition which breaks a prescribed
cap. A finite initial segment of the output already detects the failure. -/
private theorem escape {t w : Tape} {x y : ℕ → ℕ} (ht : Trace t w x y)
    (N K : ℕ) (sep : ∀ p q : ℕ, p ∈ ones t → q ∈ ones t → p < q →
      N ≤ q → p + (N+K) < q)
    {b v : Tape} (he : agree (y N+1) w v) : ¬ Capped b v K := by
  rintro ⟨u,z,hb,h0,hstep⟩
  have aligns (i : ℕ) (hi : i ≤ N) : u i = x i ∧ z i = y i := by
    have hh : y i ≤ y N := by
      rcases hi.eq_or_lt with rfl|hl
      · exact le_rfl
      · exact ((ht.pairs i).2.2.2.le.trans
          (ht.inc.monotone (show i+1 ≤ N from hl))).trans (ht.pairs N).2.2.1.le
    have := (ht.pairs i).2.2.1
    exact ⟨(ht.align hb he i).1 (by omega),(ht.align hb he i).2 (by omega)⟩
  have early (i : ℕ) (hi : i ≤ N) : y i < N := by
    induction i with
    | zero =>
      have := aligns 0 hi
      obtain ⟨hp,hq,hl,_⟩ := ht.pairs 0
      by_contra! h
      have := sep _ _ hp hq hl h
      omega
    | succ i ih =>
      have hp := ih (by omega)
      have := aligns i (by omega)
      have := aligns (i+1) hi
      have := hstep i
      obtain ⟨ha,hb',hl,_⟩ := ht.pairs (i+1)
      by_contra! h
      have := sep _ _ ha hb' hl h
      omega
  exact (not_lt_of_ge (ht.inc.id_le N))
    ((ht.pairs N).2.2.1.trans (early N le_rfl))

private theorem avoid (hc : ContinuousOn F Domain)
    (ht : ∀ a ∈ Domain, ∃ x y, Trace a (F a) x y)
    (K N : ℕ) (a : Tape) :
    ∃ t m, agree N a t ∧ ∀ b ∈ Domain, agree m t b → ¬ Capped b (F b) K := by
  obtain ⟨t,hat,hcf,hsep⟩ := Slots.extend a N (N+K)
  obtain ⟨x,y,hxy⟩ := ht t hcf
  obtain ⟨m,hm⟩ := finite_decision hc hcf (y N+1)
  exact ⟨t,m,hat,fun b hb hab => escape hxy N K hsep (hm b hb hab)⟩

private structure Next (F : Tape → Tape) (i : ℕ) (p q : Tape × ℕ) : Prop where
  extends_prefix : agree p.2 p.1 q.1
  longer : p.2 < q.2
  bits : ∃ x ≥ i, x+(Nat.unpair i).1 < q.2 ∧ q.1 x = true ∧ q.1 (x+(Nat.unpair i).1) = true
  excludes : ∀ b ∈ Domain, agree q.2 q.1 b → ¬ Capped b (F b) i

private theorem next_exists (hc : ContinuousOn F Domain)
    (ht : ∀ a ∈ Domain, ∃ x y, Trace a (F a) x y)
    (i : ℕ) (p : Tape × ℕ) : ∃ q, Next F i p q := by
  obtain ⟨t,m,hat,hex⟩ := avoid hc ht i p.2 p.1
  let x := p.2 + m + i
  let y := x + (Nat.unpair i).1
  let w : Tape := fun n => if n < x then t n else true
  refine ⟨(w,y+1),?_,?_,?_,?_⟩
  · intro j hj
    change p.1 j = w j
    rw [show w j = t j by simp [w,show j < x by unfold x; omega]]
    exact hat j hj
  · change p.2 < y+1
    unfold y x
    omega
  · exact ⟨x,by unfold x; omega,lt_add_one _,by simp [w],
      by simp [w,show ¬ x+(Nat.unpair i).1 < x by omega]⟩
  · intro b hb he
    apply hex b hb
    intro j hj
    have hx : j < x := by unfold x; omega
    have hy : j < y+1 := by unfold y; omega
    have e : w j = b j := he j hy
    simpa [w,hx] using e

/-- If every cofinite-difference input gets infinitely many ordered marked
pairs, then for one input with full D the marks violate every cap. -/
theorem continuous_counterexample (hc : ContinuousOn F Domain)
    (ht : ∀ a ∈ Domain, ∃ x y, Trace a (F a) x y) :
    ∃ a : Tape, D_A (ones a) = univ ∧ ∀ K, ¬ Capped a (F a) K := by
  choose update step using next_exists hc ht
  let p : ℕ → Tape × ℕ := Nat.rec (fun _ => false,0) update
  have hs (i : ℕ) : Next F i (p i) (p (i+1)) := step i (p i)
  have grow : StrictMono (fun i => (p i).2) := strictMono_nat_of_lt_succ fun i => (hs i).longer
  have join (i j : ℕ) (ij : i ≤ j) : agree (p i).2 (p i).1 (p j).1 := by
    induction j, ij using Nat.le_induction with
    | base => exact fun _ _ => rfl
    | succ j hj ih =>
      exact fun n hn => (ih n hn).trans ((hs j).extends_prefix n
        (hn.trans_le (grow.monotone hj)))
  let a : Tape := fun n => (p (n+1)).1 n
  have live (i : ℕ) : agree (p i).2 (p i).1 a := by
    intro n hn
    rcases le_total i (n+1) with hi|hi
    · exact join i (n+1) hi n hn
    · exact (join (n+1) i hi n (grow.id_le (n+1))).symm
  have full : D_A (ones a) = univ := by
    apply eq_univ_of_forall
    intro z
    apply (mem_iff _ _).mpr
    intro N
    let i := Nat.pair z.natAbs N
    have hi : N ≤ i := Nat.right_le_pair _ _
    have hd : (Nat.unpair i).1 = z.natAbs := by simp [i]
    obtain ⟨x,hx,hy,h₁,h₂⟩ := (hs i).bits
    have ha : x ∈ ones a := (live (i+1) x (by omega)).symm.trans h₁
    have hb : x+(Nat.unpair i).1 ∈ ones a := (live (i+1) _ hy).symm.trans h₂
    by_cases hz : 0 ≤ z
    · exact ⟨_,_,hb,ha,by omega,by omega,by omega⟩
    · exact ⟨_,_,ha,hb,by omega,by omega,by omega⟩
  have ha : a ∈ Domain := ⟨0,fun z _ => full.symm ▸ (mem_univ z)⟩
  exact ⟨a,full,fun K => (hs K).excludes a ha (live (K+1))⟩

/-- Continuity only on the promised class already contradicts success.
The excursion constant may depend on the input and need not be optimal. -/
theorem no_continuous_selector :
    ¬ ∃ F : Tape → Tape, ContinuousOn F Domain ∧ ∀ a ∈ Domain, ∃ C, Selects a (F a) C := by
  rintro ⟨f,hc,h⟩
  have ht (a : Tape) (ha : a ∈ Domain) : ∃ x y, Trace a (f a) x y := by
    obtain ⟨_,x,y,hxy⟩ := h a ha
    exact ⟨x,y,hxy.toTrace⟩
  obtain ⟨a,ha,hn⟩ := continuous_counterexample hc ht
  have hd : a ∈ Domain := ⟨0,fun z _ => ha.symm ▸ (mem_univ z)⟩
  obtain ⟨C,x,y,hxy⟩ := h a hd
  refine hn (C+y 0) ⟨x,y,hxy.toTrace,by omega,fun i => ?_⟩
  have := (hxy.change i).1
  omega

end Erdos332.Select

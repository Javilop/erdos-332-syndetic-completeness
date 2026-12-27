import SelectUpper332

/-! # Executable finite replay for arbitrary schedules

Two finite buffers of length n + h n + 1 suffice. One holds membership
bits and one holds the public schedule. The test agrees with the abstract
marking on every input, regardless of either promise. No limiting or
infinite-set decision occurs in the executable definitions.
-/

namespace Erdos332.Select
open Set Staircase
set_option autoImplicit false

namespace Scan
variable {h : ℕ → ℕ} {a : Tape} {C i l x y n : ℕ}

private instance decSafe (g : ℕ → ℕ) (u d : ℕ) : Decidable (Safe g u d) :=
  decidable_of_iff (∀ j ≤ u+d, u ≤ j → u+d ≤ j+g j)
    ⟨fun p j hj hk => p j hk hj,fun p j hj hk => p j hk hj⟩

private instance decReady (g : ℕ → ℕ) (c : ℕ) (b : Tape) (j r u v : ℕ) :
    Decidable (Ready g c b j r u v) :=
  inferInstanceAs (Decidable (r ≤ u ∧ u + tent j < v ∧ v ≤ u + (tent j+c) ∧
    Safe g u (tent j+c) ∧ b u = true ∧ b v = true))

/-- The scan checks all possible starts up to n. It never needs a
right endpoint beyond n+h(n), even if some earlier budgets are larger. -/
def seek (h : ℕ → ℕ) (C : ℕ) (a : Tape) (n i l : ℕ) : Option (ℕ × ℕ) :=
  if e : ∃ x ≤ n, ∃ y ≤ n+h n, Ready h C a i l x y then
    some (Nat.find e, Nat.find (Nat.find_spec e).2)
  else none

theorem seek_iff : seek h C a n i l = some (x,y) ↔ x ≤ n ∧ First h C a i l x y := by
  unfold seek
  split
  · rename_i e
    let u := Nat.find e
    have hu : u ≤ n := (Nat.find_spec e).1
    have f : ∃ v ≤ n+h n, Ready h C a i l u v := (Nat.find_spec e).2
    let v := Nat.find f
    have hf : First h C a i l u v := by
      refine ⟨(Nat.find_spec f).2,fun p q hp => ?_,fun q hq => ?_⟩
      · rcases le_total u p with he|he
        · exact he
        · exact Nat.find_min' e ⟨he.trans hu,q,hp.2.2.1.trans (ready_cut (he.trans hu) hp),hp⟩
      · exact Nat.find_min' f ⟨hq.2.2.1.trans (ready_cut hu hq),hq⟩
    change some (u,v) = some (x,y) ↔ _
    rw [Option.some.injEq,Prod.mk.injEq]
    exact ⟨by rintro ⟨rfl,rfl⟩; exact ⟨hu,hf⟩,fun p => first_unique hf p.2⟩
  · rename_i e
    exact ⟨(fun p => by cases p),fun p =>
      (e ⟨x,p.1,y,p.2.1.2.2.1.trans (ready_cut p.1 p.2.1),p.2.1⟩).elim⟩

/-- Failed searches terminate the finite replay, without any presumption
that the infinite input will eventually contain another eligible pair. -/
def replay (h : ℕ → ℕ) (C : ℕ) (a : Tape) (n : ℕ) : ℕ → Option (ℕ × ℕ)
  | 0 => seek h C a n 0 0
  | i+1 => (replay h C a n i).bind fun v => seek h C a n (i+1) (v.2+1)

theorem replay_iff : replay h C a n i = some (x,y) ↔ x ≤ n ∧ Selected h C a i x y := by
  induction i generalizing x y with
  | zero => exact seek_iff
  | succ i ih =>
    rw [replay,Option.bind_eq_some_iff,Selected]
    constructor
    · rintro ⟨⟨p,q⟩,hp,hq⟩
      have := seek_iff.mp hq
      exact ⟨this.1,p,q,(ih.mp hp).2,this.2⟩
    · rintro ⟨hx,p,q,hp,hq⟩
      have := order hp
      have := hq.1.1
      exact ⟨(p,q),ih.mpr ⟨by omega,hp⟩,seek_iff.mpr ⟨hx,hq⟩⟩

theorem stage_le (s : Selected h C a i x y) : i ≤ x := by
  induction i generalizing x y with
  | zero => exact Nat.zero_le _
  | succ i ih =>
    rw [Selected] at s
    obtain ⟨p,q,t,u⟩ := s
    have := ih t
    have := order t
    have := u.1.1
    omega

/-- Compute any bit k of the indicated output prefix from the finite searches. -/
def test (h : ℕ → ℕ) (C : ℕ) (a : Tape) (n k : ℕ) : Bool :=
  decide (∃ i ≤ n, (replay h C a n i).any (fun v => decide (k = v.1 ∨ k = v.2)) = true)

theorem test_spec (h : ℕ → ℕ) (C : ℕ) (a : Tape) {k : ℕ} (hk : k ≤ n) :
    test h C a n k = mark h C a k := by
  apply Bool.eq_iff_iff.mpr
  simp only [test,mark,decide_eq_true_eq,Option.any_eq_true]
  constructor
  · rintro ⟨i,_,⟨x,y⟩,hp,hq⟩
    exact ⟨i,x,y,(replay_iff.mp hp).2,hq⟩
  · rintro ⟨i,x,y,hu,hv⟩
    have := stage_le hu
    have := order hu
    exact ⟨i,by omega,(x,y),replay_iff.mpr ⟨by omega,hu⟩,hv⟩

def readAt (C n K : ℕ) (rate : Fin (n+K+1) → ℕ)
    (data : Fin (n+K+1) → Bool) (k : Fin (n+1)) : Bool :=
  let h := fun j => if hj : j < n+K+1 then rate ⟨j,hj⟩ else 0
  let a := fun j => if hj : j < n+K+1 then data ⟨j,hj⟩ else false
  test h C a n k

theorem readAt_spec (h : ℕ → ℕ) (C : ℕ) (a : Tape) (n : ℕ) (k : Fin (n+1)) :
    readAt C n (h n) (fun j => h j) (fun j => a j) k = mark h C a k := by
  let g := fun j => if j < n+h n+1 then h j else 0
  let b := fun j => if j < n+h n+1 then a j else false
  have he : Same n h g a b := ⟨fun _ hi => (ite_eq_left hi).symm,
    fun _ hi => (ite_eq_left (Nat.lt_succ_of_le hi)).symm⟩
  change test g C b n k = _
  rw [test_spec _ _ _ (Nat.le_of_lt_succ k.isLt)]
  exact (same_marks he C k k.isLt).symm

/-- Single-bit executable interface. -/
def run (h : ℕ → ℕ) (C : ℕ) (a : Tape) : Tape := fun n =>
  readAt C n (h n) (fun j => h j) (fun j => a j) ⟨n,Nat.lt_succ_self n⟩

theorem run_eq (h : ℕ → ℕ) (C : ℕ) : run h C = mark h C :=
  funext fun a => funext fun n => readAt_spec h C a n ⟨n,Nat.lt_succ_self n⟩

theorem run_correct (hg : Grows h) (C : ℕ) :
    PrefixReads h (run h C) ∧ ∀ a, Bound (ones a) C → Selects a (run h C a) C := by
  rw [run_eq]
  exact ⟨prefix_reads _ _,fun _ ha => success hg ha⟩

/-- The selected support itself is a stream of successes. Every negative
input yields only finitely many marks. No stopping time is asserted. -/
theorem run_iff (hg : Grows h) (C : ℕ) (a : Tape) :
    (∀ N, ∃ z ≥ N, run h C a z = true) ↔ Bound (ones a) C := by
  rw [run_eq]
  constructor
  · intro hm
    exact (excursions_iff _ _).mp ((selects_iff _ _).mp
      ⟨_,stages_select (stages_of_unbounded hm)⟩)
  · intro ha
    obtain ⟨x,y,hxy⟩ := success hg ha
    intro N
    exact ⟨x N,hxy.inc.id_le N,(hxy.marks _).mpr ⟨N,Or.inl rfl⟩⟩

/-- All-input version of the operational criterion. -/
theorem run_selects_iff (hg : Grows h) (C : ℕ) (a : Tape) :
    Selects a (run h C a) C ↔ Bound (ones a) C :=
  ⟨fun hs => (excursions_iff _ _).mp ((selects_iff _ _).mp ⟨_,hs⟩),
   (run_correct hg C).2 a⟩

end Scan

end Erdos332.Select

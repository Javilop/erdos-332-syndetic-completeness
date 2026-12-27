import Greedy332

/-! Exact recovery with arbitrary growth of the external activation schedule.
The extended-natural liminf of the score has the same lower cut as the optimal
signed bound. The statements below express this by elementary quantifiers,
also for the case where the liminf is infinite. -/

namespace Erdos332.Staircase

set_option autoImplicit false

/-- Least index reporting a new completed row at time y, or b y+1. -/
def score (a : Tape) (b : ℕ → ℕ) (y : ℕ) : ℕ :=
  if h : ∃ C ≤ b y, (run a C b y).level < (run a C b (y+1)).level
  then Nat.find h else b y+1

variable {a : Tape} {C : ℕ} {b : ℕ → ℕ}

theorem score_spec (a : Tape) (b : ℕ → ℕ) (y : ℕ) {k : ℕ} (hk : k ≤ b y) :
    score a b y ≤ k ↔ ∃ C ≤ k, (run a C b y).level < (run a C b (y+1)).level := by
  unfold score
  split
  · rename_i h
    exact ⟨fun h' => ⟨_,h',(Nat.find_spec h).2⟩,fun ⟨_,hc,he⟩ =>
      (Nat.find_min' h ⟨hc.trans hk,he⟩).trans hc⟩
  · rename_i h
    exact ⟨fun h' => by omega,fun ⟨c,hc,he⟩ => (h ⟨c,hc.trans hk,he⟩).elim⟩

theorem pulse_iff (a : Tape) (C : ℕ) (b : ℕ → ℕ) :
    (∀ n, ∃ y ≥ n, (run a C b y).level < (run a C b (y+1)).level) ↔ Accepts a C b := by
  have hm : Monotone (fun y => (run a C b y).level) :=
    monotone_nat_of_le_succ (level_step a C b)
  constructor
  · intro h k
    induction k with
    | zero => exact ⟨0,le_rfl⟩
    | succ k ih =>
      obtain ⟨n,hn⟩ := ih
      obtain ⟨y,hy,he⟩ := h n
      exact ⟨y+1,lt_of_le_of_lt (hn.trans (hm hy)) he⟩
  · intro h n
    by_contra hn
    have stuck (y : ℕ) : (run a C b y).level ≤ (run a C b n).level := by
      by_cases hy : y ≤ n
      · exact hm hy
      have : n ≤ y := by omega
      clear hy
      induction y, this using Nat.le_induction with
      | base => exact le_rfl
      | succ y hy ih =>
        have : (run a C b (y+1)).level ≤ (run a C b y).level :=
          le_of_not_gt (fun he => hn ⟨y,hy,he⟩)
        exact this.trans ih
    obtain ⟨y,hy⟩ := h ((run a C b n).level+1)
    have := stuck y
    omega

private theorem repeats (P : ℕ → ℕ → Prop) (k : ℕ)
    (h : ∀ n, ∃ y ≥ n, ∃ c ≤ k, P c y) : ∃ c ≤ k, ∀ n, ∃ y ≥ n, P c y := by
  induction k with
  | zero =>
    refine ⟨0,le_rfl,fun n => ?_⟩
    obtain ⟨y,hy,c,hc,hp⟩ := h n
    exact ⟨y,hy,by rwa [← show c = 0 by omega]⟩
  | succ k ih =>
    by_cases hr : ∀ n, ∃ y ≥ n, P (k+1) y
    · exact ⟨k+1,le_rfl,hr⟩
    obtain ⟨i,hi⟩ := not_forall.mp hr
    have prev (n : ℕ) : ∃ y ≥ n, ∃ c ≤ k, P c y := by
      obtain ⟨y,hy,c,hc,hp⟩ := h (i+n)
      have : c ≠ k+1 := fun e => hi ⟨y,by omega,e ▸ hp⟩
      exact ⟨y,by omega,c,by omega,hp⟩
    obtain ⟨c,hc,hp⟩ := ih prev
    exact ⟨c,by omega,hp⟩

/-- The output is at most C infinitely often exactly for the admissible C. -/
theorem recover (a : Tape) (b : ℕ → ℕ) (hb : Grows b) (C : ℕ) :
    (∀ N, ∃ y ≥ N, score a b y ≤ C) ↔ Bound (ones a) C := by
  obtain ⟨i,hi⟩ := hb C
  constructor
  · intro h
    have freq (n : ℕ) : ∃ y ≥ n, ∃ c ≤ C,
        (run a c b y).level < (run a c b (y+1)).level := by
      obtain ⟨y,hy,he⟩ := h (i+n)
      exact ⟨y,by omega,(score_spec a b y (hi y (by omega))).mp he⟩
    obtain ⟨c,hc,hp⟩ := repeats
      (fun c y => (run a c b y).level < (run a c b (y+1)).level) C freq
    obtain ⟨hpos,hgap⟩ := bound_of_accepts ((pulse_iff a c b).mp hp)
    refine ⟨by omega,fun z => ?_⟩
    obtain ⟨d,hd,h₁,h₂⟩ := hgap z
    exact ⟨d,hd,h₁,by omega⟩
  · intro h n
    obtain ⟨y,hy,he⟩ := (pulse_iff a C b).mpr (accepts_of_bound hb h) (i+n)
    exact ⟨y,by omega,(score_spec a b y (hi y (by omega))).mpr ⟨C,le_rfl,he⟩⟩

/-- The least bound is attained infinitely often and only finitely many
reported values lie strictly below it. Includes every possible finite optimum. -/
theorem optimum (a : Tape) (b : ℕ → ℕ) (hb : Grows b) (C : ℕ) :
    (Bound (ones a) C ∧ ∀ c < C, ¬ Bound (ones a) c) ↔
    (∀ N, ∃ y ≥ N, score a b y = C) ∧ (∃ i, ∀ y ≥ i, C ≤ score a b y) := by
  constructor
  · rintro ⟨h,hmin⟩
    have hpos := h.1
    have hn := mt (recover a b hb (C-1)).mp (hmin (C-1) (by omega))
    obtain ⟨i,hi⟩ := not_forall.mp hn
    have hl (y : ℕ) (hy : i ≤ y) : C ≤ score a b y := by
      by_contra! h'
      exact hi ⟨y,hy,by omega⟩
    refine ⟨fun n => ?_,i,hl⟩
    obtain ⟨y,hy,he⟩ := (recover a b hb C).mpr h (i+n)
    exact ⟨y,by omega,le_antisymm he (hl y (by omega))⟩
  · rintro ⟨h,i,hi⟩
    refine ⟨(recover a b hb C).mp (fun n => ?_), fun c hc h' => ?_⟩
    · obtain ⟨y,hy,he⟩ := h n
      exact ⟨y,hy,he.le⟩
    · obtain ⟨y,hy,he⟩ := (recover a b hb c).mpr h' i
      have := hi y hy
      omega

theorem diverges (a : Tape) (b : ℕ → ℕ) (hb : Grows b) :
    Grows (score a b) ↔ ¬ HasBoundedGaps (D_A (ones a)) := by
  constructor
  · rintro h ⟨C,hC⟩
    obtain ⟨i,hi⟩ := h (C+1)
    obtain ⟨y,hy,he⟩ := (recover a b hb C).mpr hC i
    have := hi y hy
    omega
  · intro h C
    have hn : ¬Bound (ones a) C := fun h' => h ⟨C,h'⟩
    obtain ⟨i,hi⟩ := not_forall.mp (mt (recover a b hb C).mp hn)
    refine ⟨i,fun y hy => ?_⟩
    by_contra! h'
    exact hi ⟨y,hy,h'.le⟩

end Erdos332.Staircase

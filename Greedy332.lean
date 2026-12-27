import Staircase332

/-! A deterministic online recognizer at the sharp constant.
The state before reading bit y remembers the lower endpoint of the unused
suffix, the number of completed rows, the current row length, and the previous
width. Only C candidate positions before y need be tested. The external
activation schedule need only tend to infinity. -/

namespace Erdos332.Staircase

set_option autoImplicit false

structure State where
  base : ℕ
  level : ℕ
  used : ℕ
  width : ℕ

/-- After accepting (x,y), start a new row if this row now has level+1 entries. -/
def take (s : State) (x y : ℕ) : State :=
  if s.level ≤ s.used then ⟨y+1,s.level+1,0,0⟩
  else ⟨y+1,s.level,s.used+1,y-x⟩

/-- For tie breaking, test widths in increasing order. -/
def valid (a : Tape) (s : State) (y j : ℕ) : Bool :=
  a y && decide (s.base + (s.width+j+1) ≤ y) && a (y-(s.width+j+1))

def step (a : Tape) (C b y : ℕ) (s : State) : State :=
  if s.level < b ∧ C ≤ b then
    if h : ∃ j < C, valid a s y j = true then
      take s (y-(s.width+Nat.find h+1)) y
    else s
  else { s with base := y+1 }

/-- The input budget b y allows a copy of index C to work on rows of length
at most b y, provided C ≤ b y. At a pause discard all unused inputs so far. -/
def run (a : Tape) (C : ℕ) (b : ℕ → ℕ) : ℕ → State
  | 0 => ⟨0,0,0,0⟩
  | y+1 => step a C (b y) y (run a C b y)

def Grows (b : ℕ → ℕ) : Prop := ∀ n, ∃ i, ∀ j ≥ i, n ≤ b j

/-- Unboundedly many rows have been completed. -/
def Accepts (a : Tape) (C : ℕ) (b : ℕ → ℕ) : Prop :=
  ∀ m, ∃ y, m ≤ (run a C b y).level

variable {a : Tape} {C : ℕ} {b : ℕ → ℕ}

/-- A step either scans without a legal pair, pauses, or accepts a legal pair. -/
theorem transition (a : Tape) (C : ℕ) (b : ℕ → ℕ) (y : ℕ) :
    let s := run a C b y
    let t := run a C b (y+1)
    (t = s ∧ ¬∃ x : ℕ, x ∈ ones a ∧ y ∈ ones a ∧ s.base ≤ x ∧
        x + s.width < y ∧ y ≤ x + s.width + C) ∨
    (t = { s with base := y+1 } ∧ (b y ≤ s.level ∨ b y < C)) ∨
    ∃ x : ℕ, x ∈ ones a ∧ y ∈ ones a ∧ s.base ≤ x ∧ x + s.width < y ∧
      y ≤ x + s.width + C ∧ t = take s x y := by
  let s := run a C b y
  dsimp only
  rw [run,step]
  split
  · split
    · rename_i h
      let j := Nat.find h
      obtain ⟨hj,hv⟩ : j < C ∧ valid a s y j = true := Nat.find_spec h
      simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at hv
      exact Or.inr (Or.inr ⟨_,hv.2,hv.1.1,by unfold s at *; omega,
        by unfold s at *; omega,by unfold s at *; omega,rfl⟩)
    · rename_i h
      refine Or.inl ⟨rfl, ?_⟩
      rintro ⟨x,hx,hy,h₁,h₂,h₃⟩
      apply h
      let j := y-(x+s.width+1)
      have hd : y - (s.width+j+1) = x := by unfold j; unfold s at *; omega
      refine ⟨j,by unfold j s; omega,?_⟩
      change valid a s y j = true
      simp only [valid,Bool.and_eq_true,decide_eq_true_eq,hd]
      exact ⟨⟨hy,by unfold j; unfold s at *; omega⟩,hx⟩
  · exact Or.inr (Or.inl ⟨rfl, by omega⟩)

theorem base_bounds (a : Tape) (C : ℕ) (b : ℕ → ℕ) (n : ℕ) :
    (run a C b n).level ≤ (run a C b n).base ∧ (run a C b n).base ≤ n := by
  induction n with
  | zero => exact ⟨le_rfl,le_rfl⟩
  | succ n ih =>
    rcases transition a C b n with ⟨h,_⟩|⟨h,_⟩|⟨x,_,_,_,_,_,h⟩
    · rw [h]; omega
    · rw [h]; dsimp; omega
    · rw [h,take]; split <;> dsimp <;> omega

theorem level_step (a : Tape) (C : ℕ) (b : ℕ → ℕ) (n : ℕ) :
    (run a C b n).level ≤ (run a C b (n+1)).level := by
  rcases transition a C b n with ⟨h,_⟩|⟨h,_⟩|⟨x,_,_,_,_,_,h⟩
  · rw [h]
  · rw [h]
  · rw [h,take]; split <;> dsimp <;> omega

theorem progress (hb : Grows b) (h : Bound (ones a) C) (i : ℕ) :
    ∃ j ≥ i, (run a C b i).level < (run a C b j).level ∨
      ((run a C b i).level = (run a C b j).level ∧
       (run a C b i).used < (run a C b j).used) := by
  let s := run a C b i
  obtain ⟨N,hN⟩ := hb (s.level + C + 1)
  by_contra hn
  have blocked (j : ℕ) (hj : i ≤ j) (hl : (run a C b j).level = s.level)
      (hu : (run a C b j).used = s.used) (x : ℕ) (ht : run a C b (j+1) = take (run a C b j) x j) :
      False := by
    refine hn ⟨j+1,by omega,?_⟩
    change s.level < _ ∨ (s.level = _ ∧ s.used < _)
    rw [ht,take]
    split <;> dsimp <;> omega
  have still (j : ℕ) (hj : i ≤ j) :
      (run a C b j).level = s.level ∧ (run a C b j).used = s.used ∧
      (run a C b j).width = s.width ∧ (run a C b j).base ≤ i+N := by
    induction j, hj using Nat.le_induction with
    | base => exact ⟨rfl,rfl,rfl,(base_bounds a C b i).2.trans (by omega)⟩
    | succ j hj ih =>
      rcases transition a C b j with ⟨he,_⟩|⟨he,hp⟩|⟨x,_,_,_,_,_,he⟩
      · rwa [he]
      · have : j < N := by by_contra! h'; have := hN j h'; omega
        exact he.symm ▸ (show (run a C b j).level = _ ∧ _ from
          ⟨ih.1,ih.2.1,ih.2.2.1,by dsimp; omega⟩)
      · exact (blocked j hj ih.1 ih.2.1 x he).elim
  obtain ⟨x,y,hx,hy,h₁,h₂,h₃⟩ := extend h s.width (i+N)
  have hyi : i ≤ y := by omega
  obtain ⟨hl,hu,hw,hb'⟩ := still y hyi
  rcases transition a C b y with ⟨_,hno⟩|⟨_,hp⟩|⟨z,_,_,_,_,_,he⟩
  · exact hno ⟨x,hx,hy,by omega,by omega,by omega⟩
  · have := hN y (by omega); omega
  · exact blocked y hyi hl hu z he

theorem accepts_of_bound (hb : Grows b) (h : Bound (ones a) C) : Accepts a C b := by
  have next (k : ℕ) (i : ℕ) (hi : (run a C b i).level = k) :
      ∃ j, k < (run a C b j).level := by
    by_contra hn
    have grow (u : ℕ) : ∃ t, (run a C b t).level = k ∧ u ≤ (run a C b t).used := by
      induction u with
      | zero => exact ⟨i,hi,Nat.zero_le _⟩
      | succ u ih =>
        obtain ⟨t,hl,hu⟩ := ih
        obtain ⟨j,_,hj⟩ := progress hb h t
        have : ¬ k < (run a C b j).level := fun h' => hn ⟨j,h'⟩
        exact ⟨j,by omega,by omega⟩
    have inv (n : ℕ) : (run a C b n).used ≤ (run a C b n).level := by
      induction n with
      | zero => exact le_rfl
      | succ n ih =>
        rcases transition a C b n with ⟨he,_⟩|⟨he,_⟩|⟨x,_,_,_,_,_,he⟩
        · rwa [he]
        · rw [he]; exact ih
        · rw [he,take]; split <;> dsimp <;> omega
    obtain ⟨t,ht,hu⟩ := grow (k+1)
    have := inv t
    omega
  intro m
  induction m with
  | zero => exact ⟨0,le_rfl⟩
  | succ m ih =>
    obtain ⟨i,hi⟩ := ih
    obtain ⟨j,hj⟩ := next _ i rfl
    exact ⟨j,by omega⟩

/-- Failure to extend one width gives an immediate upper bound on the number of
rows, even if the schedule is arbitrary. -/
theorem ceiling {w l : ℕ} (a : Tape) (C : ℕ) (b : ℕ → ℕ)
    (h : ¬∃ x y : ℕ, x ∈ ones a ∧ y ∈ ones a ∧ l ≤ x ∧ x + w < y ∧ y ≤ x + w + C)
    (n : ℕ) : (run a C b n).level ≤ l+w+1 ∧
      (l+w < (run a C b n).level → (run a C b n).used ≤ (run a C b n).width ∧
        (run a C b n).width ≤ w) := by
  induction n with
  | zero => simp [run]
  | succ n ih =>
    rcases transition a C b n with ⟨he,_⟩|⟨he,_⟩|⟨x,hx,hy,hl,h₁,h₂,he⟩
    · rwa [he]
    · rw [he]; exact ih
    rw [he,take]
    split
    · dsimp; omega
    · dsimp
      refine ⟨ih.1, fun ht => ?_⟩
      have := ih.2 ht
      have hbase := (base_bounds a C b n).1
      have : n ≤ x+w := by
        by_contra! hh
        exact h ⟨x,n,hx,hy,by omega,hh,by omega⟩
      omega

theorem bound_of_accepts (h : Accepts a C b) : Bound (ones a) C := by
  apply bound_of_extend
  intro w l
  by_contra hn
  obtain ⟨n,hs⟩ := h (l+w+2)
  have := (ceiling a C b hn n).1
  omega

theorem accepts_iff (a : Tape) (C : ℕ) (b : ℕ → ℕ) (hb : Grows b) :
    Accepts a C b ↔ Bound (ones a) C :=
  ⟨bound_of_accepts,accepts_of_bound hb⟩

end Erdos332.Staircase

import Recover332

/-! A single-bit implementation. Each copy stores only three counters and a
Boolean table. A proof below bounds its address space and shows that copies
above the current budget are still in their initial state for a monotone clock.
No absolute input positions or input oracle occur in the transition. -/

namespace Erdos332.Staircase

set_option autoImplicit false

structure Buffer where
  level : ℕ
  used : ℕ
  width : ℕ
  bits : ℕ → Bool

def empty : Buffer := ⟨0,0,0,fun _ => false⟩

def waiting (s : Buffer) (C : ℕ) (bit : Bool) : Buffer :=
  {s with bits := fun i =>
    if i < s.width+C then (match i with | 0 => bit | k+1 => s.bits k) else false}

def feed (s : Buffer) (C b : ℕ) (bit : Bool) : Buffer :=
  if s.level < b ∧ C ≤ b then
    if h : ∃ j < C, (bit && s.bits (s.width+j)) = true then
      if s.level ≤ s.used then ⟨s.level+1,0,0,fun _ => false⟩
      else ⟨s.level,s.used+1,s.width+Nat.find h+1,fun _ => false⟩
    else waiting s C bit
  else {s with bits := fun _ => false}

def stream (a : Tape) (C : ℕ) (b : ℕ → ℕ) : ℕ → Buffer
  | 0 => empty
  | n+1 => feed (stream a C b n) C (b n) (a n)

/-- At the start of step y, address i stands for step y-1-i, if still available. -/
def compact (a : Tape) (C y : ℕ) (s : State) : Buffer :=
  ⟨s.level,s.used,s.width,fun i =>
    if i < s.width + C then decide (s.base + (i+1) ≤ y) && a (y-(i+1)) else false⟩

private theorem clear_bits (a : Tape) (C y : ℕ) (s : State) (h : s.base = y) :
    compact a C y s = ⟨s.level,s.used,s.width,fun _ => false⟩ := by
  unfold compact
  congr 1
  funext i
  have hn : ¬s.base + (i+1) ≤ y := by omega
  simp [hn]

private theorem shift_bits (a : Tape) (C y : ℕ) (s : State) (h : s.base ≤ y) :
    waiting (compact a C y s) C (a y) = compact a C (y+1) s := by
  unfold waiting compact
  dsimp only
  congr 1
  funext i
  cases i with
  | zero =>
    have : s.base + (0+1) ≤ y+1 := by omega
    simp [this]
  | succ i =>
    by_cases hi : i+1 < s.width+C
    · have h₀ : i < s.width+C := by omega
      simp only [hi,h₀,ite_true,Nat.add_succ,Nat.succ_le_succ_iff,Nat.succ_sub_succ_eq_sub]
    · simp [hi]

private theorem feed_eq (a : Tape) (C b y : ℕ) (s : State) (hbase : s.base ≤ y) :
    feed (compact a C y s) C b (a y) = compact a C (y+1) (step a C b y s) := by
  let t := compact a C y s
  change feed t C b (a y) = _
  have ok (j : ℕ) (hj : j < C) :
      (a y && t.bits (t.width+j)) = true ↔ valid a s y j = true := by
    have hu : s.width+j < s.width+C := by omega
    simp only [t,compact,hu,ite_true,valid,Bool.and_eq_true,and_assoc]
  have equiv : (∃ j < C, (a y && t.bits (t.width+j)) = true) ↔
      (∃ j < C, valid a s y j = true) :=
    ⟨fun ⟨j,hj,hv⟩ => ⟨j,hj,(ok j hj).mp hv⟩,
     fun ⟨j,hj,hv⟩ => ⟨j,hj,(ok j hj).mpr hv⟩⟩
  have hl : t.level = s.level := rfl
  have hu : t.used = s.used := rfl
  have hw : t.width = s.width := rfl
  unfold feed step
  by_cases ha : s.level < b ∧ C ≤ b
  · have ha' : t.level < b ∧ C ≤ b := ha
    rw [ite_eq_left ha',ite_eq_left ha]
    by_cases h : ∃ j < C, valid a s y j = true
    · have h' := equiv.mpr h
      rw [dite_eq_left h',dite_eq_left h]
      have he : Nat.find h' = Nat.find h := by
        apply le_antisymm
        · obtain ⟨i,v⟩ := Nat.find_spec h
          exact Nat.find_min' h' ⟨i,(ok _ i).mpr v⟩
        · obtain ⟨i,v⟩ := Nat.find_spec h'
          exact Nat.find_min' h ⟨i,(ok _ i).mp v⟩
      rw [he,hl,hu,hw,take]
      have hv : s.base+(s.width+Nat.find h+1) ≤ y := by
        have v := (Nat.find_spec h).2
        unfold valid at v
        exact of_decide_eq_true (Bool.and_eq_true_iff.mp
          (Bool.and_eq_true_iff.mp v).1).2
      have hd : y - (y - (s.width + Nat.find h + 1)) = s.width + Nat.find h + 1 := by omega
      split
      · symm; apply clear_bits; rfl
      · rw [hd]
        symm; apply clear_bits; rfl
    · rw [dite_eq_right (mt equiv.mp h),dite_eq_right h]
      exact shift_bits a C y s hbase
  · have ha' : ¬(t.level < b ∧ C ≤ b) := ha
    rw [ite_eq_right ha',ite_eq_right ha]
    symm; apply clear_bits; rfl

theorem stream_eq (a : Tape) (C : ℕ) (b : ℕ → ℕ) (n : ℕ) :
    stream a C b n = compact a C n (run a C b n) := by
  induction n with
  | zero => symm; apply clear_bits; rfl
  | succ n ih =>
    rw [stream,ih,run]
    exact feed_eq _ _ _ _ _ (base_bounds a C b n).2

theorem stream_accepts (a : Tape) (C : ℕ) (b : ℕ → ℕ) (hb : Grows b) :
    (∀ m : ℕ, ∃ n, m ≤ (stream a C b n).level) ↔ Bound (ones a) C := by
  simp only [stream_eq,compact]
  exact accepts_iff a C b hb

/-- Bounded local counters. -/
theorem counters (a : Tape) (C : ℕ) (b : ℕ → ℕ) (n : ℕ) :
    (run a C b n).used ≤ (run a C b n).level ∧
    (run a C b n).width ≤ (run a C b n).used*C := by
  induction n with
  | zero => simp [run]
  | succ n ih =>
    rcases transition a C b n with ⟨h,_⟩|⟨h,_⟩|⟨x,_,_,_,_,_,h⟩
    · rwa [h]
    · rw [h]; exact ih
    · rw [h,take]
      split
      · simp
      · dsimp; rw [Nat.add_mul,one_mul]; omega

theorem enabled (a : Tape) (C : ℕ) (b : ℕ → ℕ) (hb : Monotone b) (n : ℕ) :
    (run a C b n).level ≤ b n ∧ (b n < C → stream a C b n = empty) := by
  induction n with
  | zero => exact ⟨Nat.zero_le _,fun _ => rfl⟩
  | succ n ih =>
    have h : b n ≤ b (n+1) := hb (Nat.le_succ n)
    constructor
    · rw [run,step]
      split
      · split
        · rw [take]; split <;> dsimp <;> omega
        · omega
      · dsimp; omega
    · intro hc
      rw [stream,ih.2 (by omega),feed,ite_eq_right (by omega)]
      rfl

/-- At time n only the copies C ≤ b n can be noninitial. In such a copy
the table is supported below (b n+1) * C. -/
theorem bounded_stream (a : Tape) (C : ℕ) (b : ℕ → ℕ) (hb : Monotone b) (n : ℕ) :
    let s := stream a C b n
    (b n < C → s = empty) ∧ s.used ≤ s.level ∧ s.level ≤ b n ∧
      s.width ≤ b n * C ∧ ∀ i ≥ (b n+1)*C, s.bits i = false := by
  obtain ⟨hl,he⟩ := enabled a C b hb n
  obtain ⟨hu,hw⟩ := counters a C b n
  have h := hw.trans (Nat.mul_le_mul_right C (hu.trans hl))
  refine ⟨he,?_⟩
  rw [stream_eq]
  refine ⟨hu,hl,h,fun i hi => ?_⟩
  rw [Nat.add_mul,one_mul] at hi
  simp only [compact,ite_eq_right (show ¬i < (run a C b n).width+C by omega)]

/-- The same score can be read from successive values of the bounded buffers. -/
def streamScore (a : Tape) (b : ℕ → ℕ) (n : ℕ) : ℕ :=
  if h : ∃ C ≤ b n, (stream a C b n).level < (stream a C b (n+1)).level
  then Nat.find h else b n+1

theorem score_eq_stream (a : Tape) (b : ℕ → ℕ) (n : ℕ) :
    score a b n = streamScore a b n := by
  have he : stream a = fun C b i => compact a C i (run a C b i) :=
    funext (fun C => funext (fun b => funext (stream_eq a C b)))
  unfold streamScore
  rw [he]
  rfl

theorem stream_recover (a : Tape) (b : ℕ → ℕ) (hb : Grows b) (C : ℕ) :
    (∀ N, ∃ y ≥ N, streamScore a b y ≤ C) ↔ Bound (ones a) C := by
  simp only [← score_eq_stream]
  exact recover a b hb C

end Erdos332.Staircase

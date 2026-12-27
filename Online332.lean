import Stream332

/-! A self-testing partition at the exact signed constant.
At each index we announce its colour before reading that bit of the input.
Either the colours of all indices eventually freeze, or every colour class
of the input inherits the stated bound. Seeing every colour even once on the
input suffices for the second alternative. There are no promises on the set. -/

namespace Erdos332.Online

open Staircase Set
set_option autoImplicit false

/-- Only indices with input bit one are members. -/
def part (a : Tape) (f : ℕ → ℕ) (c : ℕ) : Set ℕ := {n | n ∈ ones a ∧ f n = c}

def colours (C : ℕ) (b : ℕ → ℕ) (a : Tape) (n : ℕ) : ℕ :=
  (Nat.unpair (stream a C b n).level).1

def Splits (a : Tape) (f : ℕ → ℕ) (C : ℕ) : Prop :=
  ∀ c : ℕ, Bound (part a f c) C

def Visits (a : Tape) (f : ℕ → ℕ) : Prop :=
  ∀ c : ℕ, ∃ n ∈ ones a, f n = c

def Frozen (f : ℕ → ℕ) : Prop :=
  ∃ N c : ℕ, ∀ n ≥ N, f n = c

variable {a a' : Tape} {C : ℕ} {b : ℕ → ℕ}

theorem partition (a : Tape) (f : ℕ → ℕ) :
    (⋃ c, part a f c) = ones a ∧ Pairwise (fun i j => Disjoint (part a f i) (part a f j)) := by
  constructor
  · ext n
    simp [part]
  · intro i j hij
    exact disjoint_left.mpr (fun _ hi hj => hij (hi.2.symm.trans hj.2))

theorem causal (C : ℕ) (b : ℕ → ℕ) {n : ℕ} (h : ∀ i < n, a i = a' i) :
    colours C b a n = colours C b a' n := by
  have he : stream a C b n = stream a' C b n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [stream,stream,h n (by omega),ih (fun i hi => h i (by omega))]
  simp only [colours,he]

private theorem at_level (a : Tape) (C : ℕ) (b : ℕ → ℕ) (n : ℕ) :
    colours C b a n = (Nat.unpair (run a C b n).level).1 := by
  rw [colours,stream_eq]; rfl

/-- Unused points in the current suffix have the current colour. -/
private theorem same_level (a : Tape) (C : ℕ) (b : ℕ → ℕ) {x y : ℕ}
    (h : (run a C b y).base ≤ x) (hxy : x ≤ y) :
    (run a C b x).level = (run a C b y).level := by
  induction y with
  | zero => rw [show x = 0 by omega]
  | succ y ih =>
    by_cases he : x = y+1
    · rw [he]
    rcases transition a C b y with ⟨ht,_⟩|⟨ht,_⟩|⟨z,_,_,_,_,_,ht⟩
    · rw [ht] at h ⊢
      exact ih h (by omega)
    · rw [ht] at h; dsimp at h; omega
    · rw [ht,take] at h; split at h <;> dsimp at h <;> omega

/-- A missing pair on any colour blocks completion at any sufficiently high
level carrying that colour. -/
private theorem blocked {w l c k : ℕ} (hc : (Nat.unpair k).1 = c) (hk : l+w < k)
    (h : ¬∃ x y : ℕ, x ∈ part a (colours C b a) c ∧ y ∈ part a (colours C b a) c ∧
        l ≤ x ∧ x+w < y ∧ y ≤ x+w+C) (n : ℕ) :
    (run a C b n).level ≤ k ∧ ((run a C b n).level = k →
      (run a C b n).used ≤ (run a C b n).width ∧ (run a C b n).width ≤ w) := by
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
      refine ⟨ih.1,fun ht => ?_⟩
      have := ih.2 ht
      have hbase := (base_bounds a C b n).1
      have hright : colours C b a n = c := by rw [at_level,ht,hc]
      have hleft : colours C b a x = c := by
        rw [at_level,same_level a C b hl (by omega),ht,hc]
      have : n ≤ x+w := by
        by_contra! hh
        exact h ⟨x,n,⟨hx,hleft⟩,⟨hy,hright⟩,by omega,hh,by omega⟩
      omega

theorem splits_of_bound (hb : Grows b) (h : Bound (ones a) C) :
    Splits a (colours C b a) C := by
  intro c
  apply bound_of_extend
  intro w l
  by_contra hn
  let k := Nat.pair c (l+w+1)
  have hc : (Nat.unpair k).1 = c := by simp [k]
  have hk : l+w < k := Nat.right_le_pair _ _
  obtain ⟨n,hs⟩ := accepts_of_bound hb h (k+1)
  have := (blocked hc hk hn n).1
  omega

theorem bound_mono {A B : Set ℕ} (hs : A ⊆ B) (h : Bound A C) : Bound B C := by
  refine ⟨h.1,fun z => ?_⟩
  obtain ⟨d,hd,h₁,h₂⟩ := h.2 z
  refine ⟨d,(mem_iff B d).mpr (fun N => ?_),h₁,h₂⟩
  obtain ⟨x,y,hx,hy,hl,hr,he⟩ := (mem_iff A d).mp hd N
  exact ⟨x,y,hs hx,hs hy,hl,hr,he⟩

theorem splits_iff (a : Tape) (C : ℕ) (b : ℕ → ℕ) (hb : Grows b) (c : ℕ) :
    Bound (part a (colours C b a) c) C ↔ Bound (ones a) C :=
  ⟨bound_mono (fun _ h => h.1),fun h => splits_of_bound hb h c⟩

theorem visits_of_splits {f : ℕ → ℕ} (h : Splits a f C) : Visits a f := by
  intro c
  obtain ⟨x,_,hx,_⟩ := extend (h c) 0 0
  exact ⟨x,hx⟩

theorem active_of_visits {f : ℕ → ℕ} (h : Visits a f) : ¬Frozen f := by
  rintro ⟨N,c,hc⟩
  obtain ⟨B,hB⟩ := ((finite_Iio N).image f).bddAbove
  obtain ⟨n,_,hn⟩ := h (B+c+1)
  by_cases he : n < N
  · have : f n ≤ B := hB ⟨n,he,rfl⟩
    omega
  · have := hc n (by omega); omega

theorem bound_of_active (h : ¬Frozen (colours C b a)) : Bound (ones a) C := by
  apply bound_of_accepts
  intro m
  have hm : Monotone (fun y => (run a C b y).level) :=
    monotone_nat_of_le_succ (level_step a C b)
  induction m with
  | zero => exact ⟨0,Nat.zero_le _⟩
  | succ m ih =>
    obtain ⟨N,hN⟩ := ih
    by_contra hn
    refine h ⟨N,(Nat.unpair m).1,fun y hy => ?_⟩
    have hu : ¬ m+1 ≤ (run a C b y).level := fun he => hn ⟨y,he⟩
    have hl : m ≤ (run a C b y).level := hN.trans (hm hy)
    rw [at_level,show (run a C b y).level = m by omega]

/-- Every input, including a finite or empty one, has one of two behaviours.
The test for success requires only one observation of each colour. -/
theorem sharp_partition (a : Tape) (C : ℕ) (b : ℕ → ℕ) (hb : Grows b) :
    let f := colours C b a
    (Visits a f ↔ Bound (ones a) C) ∧ (¬Frozen f ↔ Bound (ones a) C) ∧
    (Visits a f → Splits a f C) ∧
    (¬Visits a f → Frozen f) := by
  have v : Visits a (colours C b a) ↔ Bound (ones a) C :=
    ⟨fun h => bound_of_active (active_of_visits h),fun h => visits_of_splits (splits_of_bound hb h)⟩
  have h : ¬Frozen (colours C b a) ↔ Bound (ones a) C :=
    ⟨bound_of_active,fun H => active_of_visits (v.mpr H)⟩
  exact ⟨v,h,fun H => splits_of_bound hb (v.mp H),fun H => Classical.byContradiction (fun hh => H (v.mpr (h.mp hh)))⟩

/-- A fixed rule for each C. Correctness quantifies over *all* tapes. -/
theorem online_partition (C : ℕ) :
    ∃ F : Tape → ℕ → ℕ,
      (∀ a a' n, (∀ i < n, a i = a' i) → F a n = F a' n) ∧
      ∀ a, (⋃ c, part a (F a) c) = ones a ∧
        Pairwise (fun i j => Disjoint (part a (F a) i) (part a (F a) j)) ∧
        (Visits a (F a) ↔ Bound (ones a) C) ∧
        (Visits a (F a) → Splits a (F a) C) ∧ (¬Visits a (F a) → Frozen (F a)) := by
  have hb : Grows id := fun i => ⟨i,fun _ h => h⟩
  refine ⟨colours C id,fun _ _ _ h => causal C id h,fun a => ?_⟩
  obtain ⟨h₁,_,h₂,h₃⟩ := sharp_partition a C id hb
  exact ⟨(partition _ _).1,(partition _ _).2,h₁,h₂,h₃⟩

end Erdos332.Online

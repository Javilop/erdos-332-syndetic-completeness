import Results

/-! # Arbitrary positional advice

A transition and each test may use the absolute position as well as the
current state and bit. No effectiveness hypotheses are imposed on these maps.
A run on [a,b) starts just before a and ends just before b.
-/

noncomputable section
namespace Erdos332.Clock
open Set
open scoped Classical
set_option autoImplicit false

abbrev Step (S : Type) := ℕ → S → Bool → S
abbrev Tests (S : Type) := ℕ → ℕ → S → Bool → Prop

variable {S : Type} (T : Step S) (P : Tests S)

def read (w : Tape) (a : ℕ) : ℕ → S → S
  | 0, s => s
  | b+1, s => if a ≤ b then T b (read w a b s) (w b) else s

def hit (w : Tape) (a b : ℕ) (s : S) (e : ℕ) : Prop :=
  ∃ n, a ≤ n ∧ n < b ∧ P e n (read T w a n s) (w n)

def recurs (s : S) (w : Tape) (e : ℕ) : Prop :=
  ∀ N, ∃ n ≥ N, P e n (read T w 0 n s) (w n)

def blank : Tape := fun _ => false
def single (y : ℕ) : Tape := fun n => decide (n = y)
def double (x y : ℕ) : Tape := fun n => decide (n = x ∨ n = y)

variable {a b c : ℕ} {u w : Tape}

@[simp] theorem read_self (w : Tape) (a : ℕ) (s : S) : read T w a a s = s := by
  cases a <;> simp [read]

theorem cut (w : Tape) (hab : a ≤ b) (hbc : b ≤ c) (s : S) :
    read T w a c s = read T w b c (read T w a b s) := by
  induction c, hbc using Nat.le_induction with
  | base => simp
  | succ c hc ih =>
    simp only [read, ite_eq_left (hab.trans hc), ite_eq_left hc, ih]

theorem read_congr (h : ∀ i, a ≤ i → i < b → u i = w i) (s : S) :
    read T u a b s = read T w a b s := by
  induction b with
  | zero => rfl
  | succ b ih =>
    by_cases hab : a ≤ b
    · simp only [read,ite_eq_left hab, h b hab (by omega)]
      rw [ih (fun i hi hj => h i hi (by omega))]
    · simp only [read,ite_eq_right hab]

theorem hit_congr (h : ∀ i, a ≤ i → i < b → u i = w i) (s : S) (e : ℕ) :
    hit T P u a b s e ↔ hit T P w a b s e := by
  unfold hit
  apply exists_congr
  intro i
  apply and_congr_right
  intro hi
  apply and_congr_right
  intro hj
  rw [h i hi hj,read_congr T (w := w) (fun n hn hn' => h n hn (hn'.trans hj))]

theorem hit_cut (w : Tape) (hab : a ≤ b) (hbc : b ≤ c) (s : S) (e : ℕ) :
    hit T P w a c s e ↔
      hit T P w a b s e ∨ hit T P w b c (read T w a b s) e := by
  constructor
  · rintro ⟨i,hi,hj,h⟩
    rcases lt_or_ge i b with hl|hl
    · exact Or.inl ⟨i,hi,hl,h⟩
    · rw [cut T w hab hl] at h
      exact Or.inr ⟨i,hl,hj,h⟩
  · rintro (⟨i,hi,hj,h⟩ | ⟨i,hi,hj,h⟩)
    · exact ⟨i,hi,hj.trans_le hbc,h⟩
    · exact ⟨i,hab.trans hi,hj,by rw [cut T w hab hi]; exact h⟩

def rankZ (a b : ℕ) : ℕ := (range (read T blank a b)).ncard

variable [Finite S]

/-- Restricting a zero segment can only increase the rank of its action. -/
theorem rank_restrict {d : ℕ} (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) :
    rankZ T a d ≤ rankZ T b c := by
  let f := read T blank c d
  let A := range (read T blank b c)
  have sub : range (read T blank a d) ⊆ f '' A := by
    rintro _ ⟨s,rfl⟩
    refine ⟨read T blank a c s,⟨read T blank a b s, (cut T blank hab hbc s).symm⟩,?_⟩
    exact (cut T blank (hab.trans hbc) hcd s).symm
  exact (ncard_le_ncard sub).trans ncard_image_le

/-- On arbitrarily long and late blocks all sufficiently long zero
segments have one common rank. Choose the largest rank attainable on
arbitrarily long and late intervals, then pass to subintervals. -/
theorem rank_blocks :
    ∃ R : ℕ, ∀ N, ∃ a b, N ≤ a ∧ a+N ≤ b ∧
      ∀ p y, a ≤ p → p+R ≤ y → y ≤ b →
        range (read T blank p y) = range (read T blank a y) := by
  let good (r : ℕ) := ∀ N, ∃ a b, N ≤ a ∧ a+N ≤ b ∧ r ≤ rankZ T a b
  let r := Nat.findGreatest good (Nat.card S)
  have h0 : good 0 := fun N => ⟨N,N+N,le_rfl,le_rfl,Nat.zero_le _⟩
  have hr : good r := Nat.findGreatest_spec (Nat.zero_le _) h0
  have hnext : ¬good (r+1) := by
    intro hn
    obtain ⟨a,b,_,_,h⟩ := hn 0
    have hu : rankZ T a b ≤ Nat.card S :=
      (ncard_le_ncard (subset_univ _)).trans (ncard_univ S).le
    have : r+1 ≤ r := Nat.le_findGreatest (h.trans hu) hn
    omega
  unfold good at hnext
  push Not at hnext
  obtain ⟨R,hR⟩ := hnext
  refine ⟨R, fun N => ?_⟩
  obtain ⟨a,b,ha,hb,hl⟩ := hr (N+R)
  refine ⟨a,b,by omega,by omega,fun p y hp hpy hy => ?_⟩
  symm
  have sub : range (read T blank a y) ⊆ range (read T blank p y) := by
    rintro _ ⟨s,rfl⟩
    exact ⟨_,(cut T blank hp (by omega : p ≤ y) s).symm⟩
  have hu : rankZ T p y ≤ r := Nat.le_of_lt_succ (hR p y (by omega) hpy)
  exact eq_of_subset_of_ncard_le sub
    (hu.trans (hl.trans (rank_restrict T le_rfl (by omega : a ≤ y) hy)))

end Erdos332.Clock

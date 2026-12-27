import ClockPlan332

/-! # Exact matching, even for countably many tests

Start from all delayed blocks. Restore short gaps on infinitely many blocks
of each required width, while protecting infinitely many witnesses to each
test that recurs on the reference run. No new test can become recurrent,
since every sufficiently late short block transfers its hits to the long one.
-/

noncomputable section
namespace Erdos332.Clock
open Set
open scoped Classical
set_option autoImplicit false

/-- Two countable lists of unbounded sets can be met unboundedly often on
opposite sides of a single partition. -/
theorem split_often (A B : ℕ → ℕ → Prop) (ha : ∀ i, Often (A i)) (hb : ∀ i, Often (B i)) :
    ∃ U : Set ℕ, (∀ i, Often (fun j => j ∈ U ∧ A i j)) ∧
                   ∀ i, Often (fun j => j ∉ U ∧ B i j) := by
  let row (j : ℕ) := (Nat.unpair j).1
  have pick : ∀ j p : ℕ, ∃ a b, p < a ∧ a < b ∧ A (row j) a ∧ B (row j) b := by
    intro j p
    obtain ⟨a,ha',ha''⟩ := ha (row j) (p+1)
    obtain ⟨b,hb',hb''⟩ := hb (row j) (a+1)
    exact ⟨a,b,ha',hb',ha'',hb''⟩
  choose u v h using pick
  let p : ℕ → ℕ := Nat.rec 0 (fun j t => v j t)
  let a (j : ℕ) := u j (p j)
  have spec (j : ℕ) : p j < a j ∧ a j < p (j+1) ∧ A (row j) (a j) ∧ B (row j) (p (j+1)) :=
    h j (p j)
  have inc : StrictMono p :=
    strictMono_nat_of_lt_succ fun i => (spec i).1.trans (spec i).2.1
  have nb (i : ℕ) : p (i+1) ∉ range a := by
    rintro ⟨j,hj⟩
    rcases le_or_gt j i with hji|hji
    · have := inc.monotone (show j+1 ≤ i+1 by omega)
      have := (spec j).2.1
      omega
    · rcases eq_or_lt_of_le (show i+1 ≤ j from hji) with hij|hij
      · have := (spec j).1
        have := congrArg p hij
        omega
      · have := inc hij
        have := (spec j).1
        omega
  refine ⟨range a,fun i N => ?_,fun i N => ?_⟩
  · let j := Nat.pair i N
    have hj : N ≤ j := Nat.right_le_pair _ _
    have hr : row j = i := by simp [row,j]
    exact ⟨a j,hj.trans (inc.id_le j |>.trans (spec j).1.le),mem_range_self j,
      by rw [← hr]; exact (spec j).2.2.1⟩
  · let j := Nat.pair i N
    have hj : N ≤ j := Nat.right_le_pair _ _
    have hr : row j = i := by simp [row,j]
    exact ⟨p (j+1),hj.trans (inc.id_le j |>.trans (inc.monotone (Nat.le_succ j))),
      nb j,by rw [← hr]; exact (spec j).2.2.2⟩

namespace Plan
variable {S : Type} (T : Step S) (P : Tests S)
variable (L : Plan) (s : S) (U : Set ℕ)

/-- Reference state entering j, independent of the set of early blocks. -/
def entry (j : ℕ) : S := read T (L.word ∅) 0 (L.p j) s

def seen (e j : ℕ) : Prop :=
  hit T P (L.pair U j) (L.p j) (L.p (j+1)) (L.entry T s j) e

theorem entry_eq (hs : Sync T P L) (j : ℕ) :
    read T (L.word U) 0 (L.p j) s = L.entry T s j := by
  unfold entry
  induction j with
  | zero => rw [L.start]; rfl
  | succ j ih =>
    have hj : L.p j ≤ L.p (j+1) := L.strict.monotone (Nat.le_succ _)
    rw [cut T _ (Nat.zero_le _) hj,cut T (L.word ∅) (Nat.zero_le _) hj,ih,
        read_congr T (L.local_word U j),read_congr T (L.local_word ∅ j)]
    by_cases h : j ∈ U
    · simpa [pair,second,h,entry] using (hs j (L.entry T s j)).1
    · simp [pair,second,h]

theorem recurs_iff (hs : Sync T P L) (e : ℕ) :
    recurs T P s (L.word U) e ↔ Often (L.seen T P s U e) := by
  have describe (j : ℕ) : L.seen T P s U e j ↔
      ∃ n, L.p j ≤ n ∧ n < L.p (j+1) ∧ P e n (read T (L.word U) 0 n s) (L.word U n) := by
    unfold seen
    rw [← hit_congr T P (L.local_word U j),← L.entry_eq T P s U hs]
    unfold hit
    apply exists_congr
    intro n
    apply and_congr_right
    intro hn
    rw [← cut T _ (Nat.zero_le _) hn]
  constructor
  · intro h N
    obtain ⟨n,hn,he⟩ := h (L.p N)
    obtain ⟨j,hj,hj'⟩ := L.index_exists n
    refine ⟨j,?_,(describe j).mpr ⟨n,hj,hj',he⟩⟩
    by_contra! hlt
    have := L.strict.monotone (show j+1 ≤ N from hlt)
    omega
  · intro h N
    obtain ⟨j,hj,he⟩ := h N
    obtain ⟨n,hn,_,hp⟩ := (describe j).mp he
    exact ⟨n,hj.trans ((L.lower j).trans hn),hp⟩

theorem few_to_long (hs : Sync T P L) {e j : ℕ} (hj : e < j)
    (h : L.seen T P s U e j) : L.seen T P s ∅ e j := by
  by_cases hu : j ∈ U
  · simp only [seen,pair,second,hu,ite_true] at h
    simpa [seen,pair,second] using (hs j (L.entry T s j)).2 e hj h
  · simpa [seen,pair,second,hu] using h

/-- All tests have identical recurrence on two streams. -/
theorem select (hs : Sync T P L) :
    ∃ U : Set ℕ, (∃ R, ∀ d ≥ R, Often (fun j => j ∈ U ∧ L.y j = L.x j + d)) ∧
      ∀ e, recurs T P s (L.word U) e ↔ recurs T P s (L.word ∅) e := by
  obtain ⟨R,hR⟩ := L.widths
  let A (i j : ℕ) := L.y j = L.x j + (R+i)
  let B (i j : ℕ) := Often (L.seen T P s ∅ i) → L.seen T P s ∅ i j
  have ha (i : ℕ) : Often (A i) := hR _ (Nat.le_add_right R i)
  have hb (i : ℕ) : Often (B i) := by
    intro N
    by_cases h : Often (L.seen T P s ∅ i)
    · obtain ⟨j,hj,hj'⟩ := h N
      exact ⟨j,hj,fun _ => hj'⟩
    · exact ⟨N,le_rfl,fun hn => (h hn).elim⟩
  obtain ⟨V,hV,hW⟩ := split_often A B ha hb
  refine ⟨V,⟨R,fun d hd => ?_⟩,fun e => ?_⟩
  · obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le hd
    exact hV i
  · rw [L.recurs_iff T P s V hs,L.recurs_iff T P s ∅ hs]
    constructor
    · intro h N
      obtain ⟨j,hj,he⟩ := h (N+e+1)
      exact ⟨j,by omega,L.few_to_long T P s V hs (by omega) he⟩
    · intro h N
      obtain ⟨j,hj,hv,he⟩ := hW e N
      exact ⟨j,hj,by simpa [seen,pair,second,hv] using he h⟩

end Plan

end Erdos332.Clock

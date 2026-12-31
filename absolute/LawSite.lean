import QuotaFinite

/-! A finite measurement is just a list of positions. A panel asks
for a lower bound on each of finitely many ordinary counts. -/
namespace Erdos332.Quota.Law
set_option autoImplicit false

abbrev Tape := ℕ → Bool
abbrev Cell := List ℕ
abbrev Panel := List Cell
def reads (a : Tape) (A : Set ℕ) : Prop := ∀ i, a i = true ↔ i ∈ A

noncomputable def tape (A : Set ℕ) : Tape := by
  classical
  exact fun i => decide (i ∈ A)

theorem tape_reads (A : Set ℕ) : reads (tape A) A := by
  intro i
  classical
  simp [tape]

def bit (a : Tape) (i : ℕ) : ℕ := if a i then 1 else 0
def count (a : Tape) : Cell → ℕ
  | [] => 0
  | i :: l => bit a i + count a l

/-- Level zero is the half threshold. Positive p requests (p+1)/(2p). -/
def price (p : ℕ) := max 1 p
def atLevel (a : Tape) (p : ℕ) (s : Cell) : Prop :=
  (p+1)*s.length ≤ 2*price p*count a s
def wins (a : Tape) (p : ℕ) (r : Panel) : Prop := ∀ s ∈ r, atLevel a p s
def test (a : Tape) (p : ℕ) (r : Panel) : Bool :=
  r.all fun s => decide ((p+1)*s.length ≤ 2*price p*count a s)

theorem test_iff (a : Tape) (p : ℕ) (r : Panel) :
    test a p r = true ↔ wins a p r := by
  simp [test, wins, atLevel]

theorem bit_le (a : Tape) (i : ℕ) : bit a i ≤ 1 := by
  unfold bit
  split <;> omega

theorem count_le (a : Tape) (s : Cell) : count a s ≤ s.length := by
  induction s with
  | nil => simp [count]
  | cons i l ih =>
    rw [count,List.length_cons]
    have := bit_le a i
    omega

theorem count_add (a : Tape) (s r : Cell) : count a (s++r) = count a s + count a r := by
  induction s with
  | nil => simp [count]
  | cons i l ih => simp only [List.cons_append,count,ih,Nat.add_assoc]

theorem at_add {a : Tape} {p : ℕ} {s r : Cell} (hs : atLevel a p s) (hr : atLevel a p r) :
    atLevel a p (s++r) := by
  unfold atLevel at *
  rw [count_add,List.length_append,Nat.mul_add,Nat.mul_add]
  exact Nat.add_le_add hs hr

theorem count_same {a b : Tape} (s : Cell) (h : ∀ i ∈ s, a i = b i) :
    count a s = count b s := by
  induction s with
  | nil => rfl
  | cons i l ih =>
    rw [count,count,ih (fun j hj => h j (List.mem_cons_of_mem _ hj))]
    simp only [bit,h i List.mem_cons_self]

theorem test_same {a b : Tape} (p : ℕ) (r : Panel) (h : ∀ i ∈ r.flatten, a i = b i) :
    test a p r = test b p r := by
  apply Bool.eq_iff_iff.mpr
  rw [test_iff,test_iff]
  have hs (s : Cell) (hmem : s ∈ r) : count a s = count b s :=
    count_same s fun _ hi => h _ (List.mem_flatten.mpr ⟨_,hmem,hi⟩)
  exact ⟨fun ha s hm => by unfold atLevel; rw [← hs s hm]; exact ha s hm,
         fun hb s hm => by unfold atLevel; rw [hs s hm]; exact hb s hm⟩

/-- All recorded positions are distinct and in order, even between cells. -/
def sortedFrom (u : ℕ) (s : Cell) : Prop :=
  (∀ i ∈ s, u ≤ i) ∧ s.Pairwise (· < ·)
def after (u : ℕ) (s : Cell) : ℕ := s.foldl max u + 1

theorem fold_ge (s : Cell) (u : ℕ) : u ≤ s.foldl max u ∧ ∀ i ∈ s, i ≤ s.foldl max u := by
  induction s generalizing u with
  | nil => simp
  | cons j l ih =>
    obtain ⟨hh,h⟩ := ih (max u j)
    simp only [List.foldl_cons, List.mem_cons]
    refine ⟨by omega,?_⟩
    rintro i (rfl | hi)
    · omega
    exact h i hi

theorem after_ge (s : Cell) (u : ℕ) : u < after u s :=
  Nat.lt_succ_of_le (fold_ge s u).1

theorem after_gt {i : ℕ} {s : Cell} (h : i ∈ s) (u : ℕ) : i < after u s :=
  Nat.lt_succ_of_le ((fold_ge s u).2 i h)

theorem sorted_join {s r : Cell} {u : ℕ}
    (hs : sortedFrom u s) (hr : sortedFrom (after u s) r) : sortedFrom u (s++r) := by
  constructor
  · intro i hi
    rcases List.mem_append.mp hi with h|h
    · exact hs.1 i h
    exact le_trans (after_ge s u).le (hr.1 i h)
  exact List.pairwise_append.mpr ⟨hs.2,hr.2,
    fun _ hi _ hj => lt_of_lt_of_le (after_gt hi u) (hr.1 _ hj)⟩

end Erdos332.Quota.Law

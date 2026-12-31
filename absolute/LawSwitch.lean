import LawCeiling

/-! The two panels at each date are fixed. The switching circuit has
access to one Boolean per date. It keeps records separately by level. -/
namespace Erdos332.Quota.Law
set_option autoImplicit false

def level (n : ℕ) := left (left n)
def size (n : ℕ) := max (level n) (right (left n)) + 1
def offer (n : ℕ) := bank (size n) (right n)
def reserve (n : ℕ) := bank (n+1) 0
def readBit (a : Tape) (n : ℕ) := test a (level n) (offer n)

def isRecord (b : Tape) (n : ℕ) : Bool :=
  b n && (List.range n).all fun j =>
    !(b j && decide (level j = level n) && decide (size n ≤ size j))

def output (b : Tape) (n : ℕ) : Panel := if isRecord b n then offer n else reserve n
def depth (b : Tape) (n : ℕ) : ℕ := if isRecord b n then size n else n+1
def board (a : Tape) := output (readBit a)

theorem sizes (n : ℕ) : level n < size n ∧ size n ≤ n+1 := by
  have hd (m : ℕ) : left m ≤ m ∧ right m ≤ m := by
    have hu : Nat.pair (left m) (right m) = m := Nat.pair_unpair m
    exact ⟨le_of_le_of_eq (Nat.left_le_pair _ _) hu,le_of_le_of_eq (Nat.right_le_pair _ _) hu⟩
  have := hd n
  have := hd (left n)
  unfold size level
  omega

theorem scheduled {p t : ℕ} (h : p < t) (c : ℕ) :
    ∃ n, level n = p ∧ size n = t ∧ right n = c := by
  refine ⟨Nat.pair (Nat.pair p (t-1)) c,?_⟩
  simp only [size,level,(digits ..).1,(digits ..).2]
  exact ⟨True.intro,by omega,True.intro⟩

theorem gate (b : Tape) (n : ℕ) :
    isRecord b n = true ↔ b n = true ∧
      ∀ j < n, b j = true → level j = level n → size j < size n := by
  simp only [isRecord,Bool.and_eq_true,List.all_eq_true,List.mem_range,
    Bool.not_eq_true']
  grind

theorem output_code (b : Tape) (n : ℕ) :
    ∃ c, output b n = bank (depth b n) c := by
  unfold output depth offer reserve
  split
  · exact ⟨_,rfl⟩
  · exact ⟨_,rfl⟩

theorem depth_bounds (b : Tape) (n : ℕ) : 0 < depth b n ∧ depth b n ≤ n+1 := by
  have := sizes n
  unfold depth
  split <;> omega

theorem form (b : Tape) (n : ℕ) :
    sortedFrom (depth b n) (output b n).flatten ∧
    (output b n).length = depth b n ∧
    ∀ s ∈ output b n, 2 * depth b n ≤ s.length := by
  obtain ⟨c,hc⟩ := output_code b n
  rw [hc]
  exact bank_shape _ _

theorem hits_record (b : Tape) (p K : ℕ)
    (h : ∃ n, b n = true ∧ level n = p ∧ K < size n) :
    ∃ n ≥ K, isRecord b n = true ∧ level n = p := by
  let n := Nat.find h
  obtain ⟨hb,hp,hk⟩ := (show b n = true ∧ level n = p ∧ K < size n from Nat.find_spec h)
  refine ⟨n,by have := sizes n; omega,(gate _ _).mpr ⟨hb,?_⟩,hp⟩
  intro j hj hj' hl
  by_contra hn
  exact Nat.find_min h hj ⟨hj',hl.trans hp,by omega⟩

theorem first_at_size {b : Tape} {n : ℕ} (ha : isRecord b n = true) :
    ∀ j < n, ¬(b j = true ∧ level j = level n ∧ size j = size n) := by
  rintro j hj ⟨hb,hl,hs⟩
  exact ne_of_lt ((gate b n).mp ha |>.2 j hj hb hl) hs

theorem escape (b : Tape) (K : ℕ) : ∃ N, ∀ n ≥ N, K < depth b n := by
  classical
  let P (p : ℕ × ℕ) (n : ℕ) := b n = true ∧ level n = p.1 ∧ size n = p.2
  let first (p : ℕ × ℕ) := if h : ∃ n, P p n then Nat.find h else 0
  obtain ⟨C,hC⟩ := (((Set.finite_Iic K).prod (Set.finite_Iic K)).image first).bddAbove
  refine ⟨C+K+1,?_⟩
  intro n hn
  unfold depth
  split
  next ha =>
    by_contra h
    let p := (level n,size n)
    have hmem : p ∈ (Set.Iic K) ×ˢ (Set.Iic K) :=
      ⟨le_trans (sizes n).1.le (le_of_not_gt h),le_of_not_gt h⟩
    have hx : P p n := ⟨((gate b n).mp ha).1,rfl,rfl⟩
    have hh : ∃ j, P p j := ⟨n,hx⟩
    have hw : first p ≤ C := hC ⟨_,hmem,rfl⟩
    unfold first at hw
    rw [dite_eq_left hh] at hw
    exact first_at_size ha (Nat.find hh) (by omega) (Nat.find_spec hh)
  omega

end Erdos332.Quota.Law

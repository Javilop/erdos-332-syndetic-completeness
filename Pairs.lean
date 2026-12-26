import Criterion

/-! Disjoint, widely separated two-point supports. The padding parameter is arbitrary.
The support (m,n,r) can contribute only for r ≤ n and then reads one input bit. -/
noncomputable section
namespace Erdos332
open Set
open scoped Classical

def loc (i : ℕ) := Nat.unpair (Nat.unpair i).1
def mulIdx (i : ℕ) := (Nat.unpair i).2
def encode (m n r : ℕ) := Nat.pair (Nat.pair m n) r
@[simp] theorem loc_encode (m n r : ℕ) : loc (encode m n r) = (m,n) := by
  simp [loc,encode]
@[simp] theorem mul_encode (m n r : ℕ) : mulIdx (encode m n r) = r := by
  simp [mulIdx,encode]
theorem enc_loc (i : ℕ) : encode (loc i).1 (loc i).2 (mulIdx i) = i := by
  simp [encode,loc,mulIdx]

def width (i : ℕ) := 2 ^ (loc i).1 * (mulIdx i + 1)
def start (p : ℕ → ℕ) : ℕ → ℕ
  | 0 => p 0 + 1
  | i + 1 => start p i + width i + i + 1 + p (i+1)
def slot (p : ℕ → ℕ) (i a : ℕ) : Prop :=
  a = start p i ∨ a = start p i + width i

theorem start_ge (p : ℕ → ℕ) (i : ℕ) : i ≤ start p i ∧ p i ≤ start p i := by
  cases i <;> simp only [start] <;> omega

theorem start_mono (p : ℕ → ℕ) : StrictMono (start p) := by
  apply strictMono_nat_of_lt_succ
  intro i
  rw [start]
  omega

theorem separate {p : ℕ → ℕ} {a b i j : ℕ} (h : i < j)
    (hi : slot p i a) (hj : slot p j b) : a + i < b := by
  have H := (start_mono p).monotone (show i + 1 ≤ j from h)
  rw [start] at H
  unfold slot at hi hj
  omega

theorem unique_slot {p : ℕ → ℕ} {a i j : ℕ}
    (hi : slot p i a) (hj : slot p j a) : i = j := by
  rcases lt_trichotomy i j with h|h|h
  · have := separate h hi hj
    omega
  · exact h
  · have := separate h hj hi
    omega

def live (x : MatrixBits) (i : ℕ) : Prop :=
  mulIdx i ≤ (loc i).2 ∧ x (loc i) = true

def output (p : ℕ → ℕ) (x : MatrixBits) : Tape :=
  fun a => decide (∃ i : ℕ, slot p i a ∧ live x i)

theorem mem_out {p : ℕ → ℕ} {x : MatrixBits} {a : ℕ} :
    a ∈ ones (output p x) ↔ ∃ i : ℕ, slot p i a ∧ live x i := by
  simp [ones,output]

theorem continuous_output (p : ℕ → ℕ) : Continuous (output p) := by
  apply continuous_pi
  intro a
  by_cases h : ∃ i, slot p i a ∧ mulIdx i ≤ (loc i).2
  · obtain ⟨i,hi,hr⟩ := h
    have eq : (fun x => output p x a) = fun x : MatrixBits => x (loc i) := by
      funext x
      apply Bool.eq_iff_iff.mpr
      change a ∈ ones (output p x) ↔ _
      rw [mem_out]
      constructor
      · rintro ⟨j,hj,_,hjx⟩
        rwa [unique_slot hi hj]
      · exact fun hxi => ⟨i,hi,hr,hxi⟩
    rw [eq]
    exact continuous_apply _
  · have eq : (fun x => output p x a) = fun _ : MatrixBits => false := by
      funext x
      apply Bool.eq_false_iff.mpr
      intro hx
      obtain ⟨i,hi,hr,_⟩ := (mem_out (p := p) (x := x) (a := a)).mp hx
      exact h ⟨i,hi,hr⟩
    rw [eq]
    exact continuous_const

theorem high_index {p : ℕ → ℕ} {i a K : ℕ} (h : slot p i a) (hk : start p K ≤ a) :
    K ≤ i := by
  by_contra! hlt
  have := separate hlt h (show slot p K (start p K) from Or.inl rfl)
  omega

theorem recurrent_slot {p : ℕ → ℕ} {x : MatrixBits} {d : ℤ}
    (h : d ∈ D_A (ones (output p x))) (hd : d ≠ 0) (K : ℕ) :
    ∃ i ≥ K, live x i ∧ d.natAbs = width i := by
  let L := K + d.natAbs
  obtain ⟨a,b,ha,hb,h₁,h₂,he⟩ := (mem_iff _ _).mp h (start p L)
  obtain ⟨i,hi,hx⟩ := mem_out.mp ha
  obtain ⟨j,hj,_⟩ := mem_out.mp hb
  have ia := high_index hi h₁
  have jb := high_index hj h₂
  unfold L at ia jb
  rcases lt_trichotomy i j with hij|hij|hij
  · have := separate hij hi hj
    omega
  · subst j
    refine ⟨i,by omega,hx,?_⟩
    unfold slot at hi hj
    omega
  · have := separate hij hj hi
    omega

end Erdos332

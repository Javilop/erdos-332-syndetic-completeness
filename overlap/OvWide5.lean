import OvWide3

/-! Any input with recurring zero contains a subcollection of isolated
pairs preserving every recurring nonnegative difference. -/
namespace Erdos332.Overlap.Cycle
open Finset
noncomputable section
open scoped Classical
set_option autoImplicit false

def thin (A : Set ℕ) : Prop :=
  ∀ R : ℕ, ∃ B : ℕ, ∀ b ≥ B, ∃ x y : ℕ,
    ∀ a ∈ A, b ≤ a → a ≤ b+R → a = x ∨ a = y

def picked (p : ℕ → ℕ × ℕ) : Set ℕ :=
  {z | ∃ i, z = (p i).1 ∨ z = (p i).2}

theorem isolated (p : ℕ → ℕ × ℕ)
    (ord : ∀ i, (p i).2 ≤ (p i).1)
    (sep : ∀ i, (p i).1+i < (p (i+1)).2) : thin (picked p) := by
  have inc : StrictMono (fun i => (p i).2) := strictMono_nat_of_lt_succ fun i =>
    (ord i).trans_lt ((Nat.le_add_right _ _).trans_lt (sep i))
  have dist : ∀ i j : ℕ, i < j → (p i).1+i < (p j).2 := by
    intro i j h
    exact (sep i).trans_le (inc.monotone (show i+1 ≤ j from h))
  intro R
  refine ⟨(p R).2,?_⟩
  intro b hb
  by_cases h : ∃ a ∈ picked p, b ≤ a ∧ a ≤ b+R
  · obtain ⟨a,⟨i,hi⟩,ha,h₁⟩ := h
    refine ⟨(p i).1,(p i).2,?_⟩
    rintro c ⟨j,hj⟩ hc h₂
    have hu := ord i
    have hv := ord j
    have ei : R ≤ i := by
      by_contra! e
      have := dist _ _ e
      omega
    have ej : R ≤ j := by
      by_contra! e
      have := dist _ _ e
      omega
    rcases lt_trichotomy i j with hij|hij|hij
    · have := dist _ _ hij
      omega
    · exact hij.symm ▸ hj
    · have := dist _ _ hij
      omega
  · exact ⟨0,0,fun c hc hl hu => False.elim (h ⟨c,hc,hl,hu⟩)⟩

theorem thin_copy (A : Set ℕ) (zero : 0 ∈ D_A A) :
    ∃ B : Set ℕ, B ⊆ A ∧ thin B ∧
      ∀ d : ℕ, (d:ℤ) ∈ D_A A → (d:ℤ) ∈ D_A B := by
  let f (i : ℕ) := if ((Nat.unpair i).1:ℤ) ∈ D_A A then (Nat.unpair i).1 else 0
  have ready : ∀ i b : ℕ, ∃ p : ℕ × ℕ, p.1 ∈ A ∧ p.2 ∈ A ∧ b ≤ p.2 ∧
      (p.1:ℤ)-p.2 = (f i:ℤ) := by
    intro i b
    have hy : (f i:ℤ) ∈ D_A A := by
      unfold f
      split
      · assumption
      · simpa using zero
    obtain ⟨x,y,hx,hy',_,hl,eq⟩ := (mem_iff _ _).mp hy b
    exact ⟨(x,y),hx,hy',hl,eq⟩
  choose pick hp using ready
  let p : ℕ → ℕ × ℕ := Nat.rec (pick 0 0) (fun i prev => pick (i+1) (prev.1+i+1))
  have step : ∀ i, p (i+1) = pick (i+1) ((p i).1+i+1) := fun i => rfl
  have both : ∀ i, (p i).1 ∈ A ∧ (p i).2 ∈ A ∧ ((p i).1:ℤ)-(p i).2 = (f i:ℤ) := by
    intro i
    cases i with
    | zero => exact ⟨(hp 0 0).1,(hp 0 0).2.1,(hp 0 0).2.2.2⟩
    | succ i =>
      rw [step]
      exact ⟨(hp _ _).1,(hp _ _).2.1,(hp _ _).2.2.2⟩
  have ord : ∀ i, (p i).2 ≤ (p i).1 := fun i => by have := (both i).2.2;omega
  have sep : ∀ i, (p i).1+i < (p (i+1)).2 := by
    intro i
    rw [step]
    exact (hp _ _).2.2.1
  refine ⟨picked p,?_,isolated p ord sep,?_⟩
  · rintro a ⟨i,h|h⟩
    · exact h.symm ▸ (both i).1
    · exact h.symm ▸ (both i).2.1
  intro d hd
  rw [mem_iff]
  intro b
  let i := Nat.pair d b
  have hi : b ≤ i := Nat.right_le_pair _ _
  have ei : f i = d := by simp [f,i,hd]
  have low : i ≤ (p i).2 := by
    have inc : StrictMono (fun j => (p j).2) := strictMono_nat_of_lt_succ fun j =>
      (ord j).trans_lt ((Nat.le_add_right _ _).trans_lt (sep j))
    exact inc.id_le i
  exact ⟨(p i).1,(p i).2,⟨i,Or.inl rfl⟩,⟨i,Or.inr rfl⟩,
    hi.trans (low.trans (ord i)),hi.trans low,by rw [(both i).2.2,ei]⟩

end
end Erdos332.Overlap.Cycle

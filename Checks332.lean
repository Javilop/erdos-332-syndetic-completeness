import Answer332
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Four independent counterexamples to dropping parts of the criterion.
All four use the very same set. -/
namespace Erdos332.Tests
open Set Staircase
set_option autoImplicit false

def sample : Set ℕ := {a | ∃ n : ℕ, n*n ≤ a ∧ a ≤ n*n+1}

lemma distinct {i j : ℕ} (h : i < j) : i*i+2*i+1 ≤ j*j := by
  have H := Nat.mul_self_le_mul_self (show i+1 ≤ j by omega)
  nlinarith only [H]

theorem obstruction : ¬ HasBoundedGaps (D_A sample) := by
  rintro ⟨C,hC,h⟩
  obtain ⟨d,hd,h₀,h₁⟩ := h 2
  obtain ⟨y,x,⟨j,hj,hj'⟩,⟨i,hi,hi'⟩,_,hx,he⟩ :=
    (mem_iff _ _).mp hd ((C+3)*(C+3)+2)
  have hij : i < j := lt_of_not_ge fun hl => by have := Nat.mul_self_le_mul_self hl; omega
  have hiC : C+3 < i := lt_of_not_ge fun hl => by have := Nat.mul_self_le_mul_self hl; omega
  have := distinct hij
  omega

def Pairs (x y : ℕ → ℕ) : Prop :=
  ∀ i, x i ∈ sample ∧ y i ∈ sample ∧ x i < y i ∧ y i < x (i+1)

def Steps (u : ℕ → ℕ) : Prop :=
  ∀ i, u (i+1) ≤ u i + 4 ∧ u i ≤ u (i+1) + 4

def Returns (u : ℕ → ℕ) : Prop := ∀ N, ∃ i ≥ N, u i ≤ 4

def High (u : ℕ → ℕ) : Prop := ∀ B, ∃ i, B < u i

def left (i : ℕ) := (2*i+1)*(2*i+1)

lemma choice (u : ℕ → ℕ) (h : ∀ i, u i = 1 ∨ u i = 4*i+3) :
    Pairs left (fun i => left i + u i) := by
  intro i
  have H : left i + (4*i+3) = (2*i+2)*(2*i+2) := by unfold left; ring
  have H' : (2*i+2)*(2*i+2) < left (i+1) :=
    Nat.mul_self_lt_mul_self (by omega)
  dsimp only
  refine ⟨⟨2*i+1,le_rfl,by unfold left; omega⟩,?_,?_,?_⟩
  · rcases h i with l|l
    · exact ⟨2*i+1,by unfold left; omega,by unfold left; omega⟩
    · rw [l,H]
      exact ⟨2*i+2,le_rfl,by omega⟩
  · rcases h i with l|l <;> omega
  · rcases h i with l|l <;> omega

theorem drop_returns :
    ∃ x u : ℕ → ℕ, Pairs x (fun i => x i + u i) ∧ Steps u ∧ High u :=
  ⟨left,fun i => 4*i+3,choice _ (fun _ => Or.inr rfl),
   fun i => by dsimp only; omega,fun B => ⟨B,by dsimp only; omega⟩⟩

theorem drop_unbounded :
    ∃ x u : ℕ → ℕ, Pairs x (fun i => x i + u i) ∧ Steps u ∧ Returns u :=
  ⟨left,fun _ => 1,choice _ (fun _ => Or.inl rfl),
   fun _ => by dsimp only; decide,fun N => ⟨N,le_rfl,by dsimp only; decide⟩⟩

theorem drop_steps :
    ∃ x u : ℕ → ℕ, Pairs x (fun i => x i + u i) ∧ Returns u ∧ High u := by
  let u := fun i : ℕ => if i%2 = 0 then 1 else 4*i+3
  refine ⟨left,u,choice u (fun i => by unfold u; split <;> simp),fun N => ?_,fun B => ?_⟩
  · exact ⟨2*N,by omega,by simp [u]⟩
  · exact ⟨2*B+1,by unfold u; split <;> omega⟩

theorem drop_order :
    ∃ x u : ℕ → ℕ, (∀ i, x i ∈ sample ∧ x i + u i ∈ sample ∧ 0 < u i) ∧
      Steps u ∧ Returns u ∧ High u := by
  refine ⟨fun i => left (tent i),fun i => 4*tent i+3,fun i => ?_,fun i => ?_,
    fun N => ?_,fun B => ?_⟩
  · have H := choice (fun i => 4*i+3) (fun _ => Or.inr rfl) (tent i)
    exact ⟨H.1,H.2.1,by dsimp only; omega⟩
  · dsimp only
    have := tent_step i
    omega
  · exact ⟨N*N,Nat.le_mul_self N,by simp [tent_zero]⟩
  · exact ⟨B*B+B,by dsimp only; rw [tent_peak]; omega⟩

end Erdos332.Tests

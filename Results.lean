import Diagonal
import Sparse

namespace Erdos332
open Set
open scoped Classical

/-- The equivalent unsigned, inclusive-window formulation in the manuscript. -/
def NaturalTails (A : Set ℕ) : Prop :=
  ∃ M : ℕ, ∀ N n : ℕ, ∃ a b : ℕ, a ∈ A ∧ b ∈ A ∧ N ≤ a ∧ a < b ∧
    n ≤ b - a ∧ b - a ≤ n + M

theorem natural_iff (A : Set ℕ) : NaturalTails A ↔ HasBoundedGaps (D_A A) := by
  rw [← tails_iff]
  constructor
  · rintro ⟨M,h⟩
    refine ⟨2*M+3,by omega,fun N z => ?_⟩
    by_cases hz : 0 ≤ z
    · obtain ⟨a,b,ha,hb,hN,hab,h₁,h₂⟩ := h N z.toNat
      exact ⟨b,a,hb,ha,by omega,hN,by omega,by omega⟩
    by_cases hw : z + M ≤ 0
    · obtain ⟨a,b,ha,hb,hN,hab,h₁,h₂⟩ := h N (-z - M).toNat
      exact ⟨a,b,ha,hb,hN,by omega,by omega,by omega⟩
    · obtain ⟨a,b,ha,hb,hN,hab,h₁,h₂⟩ := h N 0
      exact ⟨b,a,hb,ha,by omega,hN,by omega,by omega⟩
  · rintro ⟨M,_,h⟩
    refine ⟨M,fun N n => ?_⟩
    obtain ⟨b,a,hb,ha,_,hN,hl,hu⟩ := h N (n+1)
    exact ⟨a,b,ha,hb,hN,by omega,by omega,by omega⟩

theorem zero_mem {A : Set ℕ} {d : ℤ} (h : d ∈ D_A A) : (0 : ℤ) ∈ D_A A := by
  apply (mem_iff _ _).mpr
  intro N
  obtain ⟨a,_,ha,_,hN,_,_⟩ := (mem_iff _ _).mp h N
  exact ⟨a,a,ha,ha,hN,hN,sub_self _⟩

def many (A : Set ℕ) : Prop :=
  ∃ m : ℕ, ∀ d : ℤ, (2^m : ℤ) ∣ d → d ∈ D_A A

theorem many_of_source (p : ℕ → ℕ) {x : MatrixBits} (h : x ∈ S₃) :
    many (ones (output p x)) := by
  obtain ⟨m,hm⟩ := h
  refine ⟨m,fun d hd => ?_⟩
  by_cases hn : d = 0
  · subst d
    have hn : 0 < (2 : ℕ)^m := Nat.pow_pos (by decide)
    have hp : (0 : ℤ) < 2 ^ m := by exact_mod_cast hn
    exact zero_mem (multiples (m := m) hm p hp.ne' dvd_rfl)
  · exact multiples (m := m) hm p hn hd

def budget (g : ℕ → ℕ) : Set Tape :=
  {x | ∀ N : ℕ, (ones x ∩ Iic N).ncard ≤ g N}

theorem budget_closed (g : ℕ → ℕ) : IsClosed (budget g) := by
  rw [← isOpen_compl_iff,isOpen_iff_forall_mem_open]
  intro x hx
  change ¬ ∀ N : ℕ, (ones x ∩ Iic N).ncard ≤ g N at hx
  obtain ⟨N,hN⟩ := not_forall.mp hx
  refine ⟨_,?_,cylinder_open (N+1) x,fun _ _ => rfl⟩
  intro y hy hb
  have he : ones x ∩ Iic N = ones y ∩ Iic N := by
    ext i
    by_cases hi : i ≤ N
    · simp [ones,hi,hy i (by omega)]
    · simp [hi]
  apply hN
  rw [he]
  exact hb N

/-- The same continuous reduction simultaneously controls all interval averages
and every initial count. Both promises use the signed difference set. -/
theorem sparse_universal (g : ℕ → ℕ) (hg : Monotone g)
    (hu : ∀ M : ℕ, ∃ n, M ≤ g n) (P : Set Tape) (hp : SigmaThree P) :
    ∃ F : Tape → Tape, Continuous F ∧ F ⁻¹' locus = P ∧ ∀ x,
      F x ∈ budget g ∧ BanachZero (ones (F x)) ∧
      (x ∈ P → many (ones (F x))) ∧ (x ∉ P → D_A (ones (F x)) ⊆ {0}) := by
  obtain ⟨p,hb⟩ := exists_sparse_padding g hg hu
  obtain ⟨f,hf,h⟩ := universal hp p
  refine ⟨output p ∘ f,(continuous_output p).comp hf,Set.ext fun x => (h x).2,
    fun x => ⟨hb _ ,output_banachZero _ _,?_,?_⟩⟩
  · exact fun hx => many_of_source p ((h x).1.mpr hx)
  · exact fun hx => finite_columns (fun k => hx ((h x).1.mp k)) p

theorem sparse_barrier (g : ℕ → ℕ) (hg : Monotone g) (hu : ∀ M : ℕ, ∃ n, M ≤ g n)
    (P : Set Tape)
    (yes : ∀ x ∈ budget g, BanachZero (ones x) → many (ones x) → x ∈ P)
    (no : ∀ x ∈ budget g, BanachZero (ones x) → D_A (ones x) ⊆ {0} → x ∉ P) :
    ¬ PiThree P := by
  intro hp
  obtain ⟨D,hD,hnot⟩ := strict
  obtain ⟨F,hF,_,h⟩ := sparse_universal g hg hu D hD
  have eq : F ⁻¹' P = D := by
    ext x
    obtain ⟨hb,hz,h₁,h₂⟩ := h x
    exact ⟨fun hy => Classical.byContradiction (fun hn => no _ hb hz (h₂ hn) hy),fun hy => yes _ hb hz (h₁ hy)⟩
  exact hnot (eq ▸ pi_pullback hp hF)

end Erdos332

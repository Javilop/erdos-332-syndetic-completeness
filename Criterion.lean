/-
Definitions D_A and HasBoundedGaps adapted verbatim from FormalConjectures/ErdosProblems/332.lean,
Copyright 2025 The Formal Conjectures Authors. Licensed under Apache 2.0.
https://www.apache.org/licenses/LICENSE-2.0
-/
import Mathlib.Data.Nat.Pairing
import Mathlib.Topology.Instances.Discrete
import Mathlib.Topology.Constructions
import Mathlib.Data.Int.Interval
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Order.Bounds.Lattice
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Set.Card

namespace Erdos332
open Set
open scoped Classical

noncomputable def D_A (A : Set ℕ) : Set ℤ :=
  { d : ℤ | Set.Infinite { (a, b) : ℕ × ℕ | a ∈ A ∧ b ∈ A ∧ (a : ℤ) - (b : ℤ) = d } }

def HasBoundedGaps (S : Set ℤ) : Prop :=
  ∃ M : ℕ, M > 0 ∧ ∀ z : ℤ, ∃ s ∈ S, z ≤ s ∧ s < z + (M : ℤ)

def witnesses (A : Set ℕ) (d : ℤ) : Set (ℕ × ℕ) :=
  {p | p.1 ∈ A ∧ p.2 ∈ A ∧ (p.1 : ℤ) - p.2 = d}

theorem mem_iff (A : Set ℕ) (d : ℤ) :
    d ∈ D_A A ↔ ∀ N : ℕ, ∃ a b : ℕ, a ∈ A ∧ b ∈ A ∧ N ≤ a ∧ N ≤ b ∧ (a : ℤ) - b = d := by
  change (witnesses A d).Infinite ↔ _
  constructor
  · intro h N
    obtain ⟨⟨a,b⟩,hp,hout⟩ := h.exists_notMem_finite
      ((finite_Iic (N + d.natAbs)).prod (finite_Iic (N + d.natAbs)))
    change ¬ (a ≤ N + d.natAbs ∧ b ≤ N + d.natAbs) at hout
    change a ∈ A ∧ b ∈ A ∧ (a : ℤ) - b = d at hp
    exact ⟨a,b,hp.1,hp.2.1,by omega,by omega,hp.2.2⟩
  · intro h hfin
    obtain ⟨B,hB⟩ := (hfin.image Prod.fst).bddAbove
    obtain ⟨a,b,ha,hb,hN,_,hd⟩ := h (B+1)
    have : a ≤ B := hB ⟨(a,b),⟨ha,hb,hd⟩,rfl⟩
    omega

/-- Only individual membership queries, no recurrence predicate, occur in the matrix. -/
def window (A : Set ℕ) (M N : ℕ) (z : ℤ) : Prop :=
  ∃ a b : ℕ, a ∈ A ∧ b ∈ A ∧ N ≤ a ∧ N ≤ b ∧
    z ≤ (a : ℤ) - b ∧ (a : ℤ) - b < z + M

def UniformTails (A : Set ℕ) : Prop :=
  ∃ M : ℕ, M > 0 ∧ ∀ (N : ℕ) (z : ℤ), window A M N z

theorem tails_iff (A : Set ℕ) : UniformTails A ↔ HasBoundedGaps (D_A A) := by
  constructor
  · rintro ⟨M,hM,h⟩
    refine ⟨M,hM,fun z => ?_⟩
    by_contra hn
    have small : ∀ d ∈ Ico z (z+(M : ℤ)), (witnesses A d).Finite := by
      intro d hd
      by_contra hi
      exact hn ⟨d,hi,hd.1,hd.2⟩
    obtain ⟨B,hB⟩ := (((finite_Ico z (z+(M : ℤ))).biUnion small).image Prod.fst).bddAbove
    obtain ⟨a,b,ha,hb,ha',_,hl,hu⟩ := h (B+1) z
    have bound : a ≤ B := by
      apply hB
      exact ⟨(a,b), mem_biUnion ⟨hl,hu⟩ ⟨ha,hb,rfl⟩, rfl⟩
    omega
  · rintro ⟨M,hM,h⟩
    refine ⟨M,hM,fun N z => ?_⟩
    obtain ⟨d,hd,hl,hu⟩ := h z
    obtain ⟨a,b,ha,hb,ha',hb',he⟩ := (mem_iff A d).mp hd N
    exact ⟨a,b,ha,hb,ha',hb',by omega,by omega⟩

def erdos_332.answer := UniformTails

theorem erdos_332 (A : Set ℕ) : erdos_332.answer A → HasBoundedGaps (D_A A) :=
  (tails_iff A).mp

abbrev Tape := ℕ → Bool
abbrev MatrixBits := ℕ × ℕ → Bool
def ones (x : Tape) : Set ℕ := {a | x a = true}
def locus : Set Tape := {x | HasBoundedGaps (D_A (ones x))}
def S₃ : Set MatrixBits := {x | ∃ m, ∀ N : ℕ, ∃ n ≥ N, x (m,n) = true}

theorem window_open (M N : ℕ) (z : ℤ) : IsOpen {x : Tape | window (ones x) M N z} := by
  rw [isOpen_iff_forall_mem_open]
  rintro x ⟨a,b,ha,hb,h₁,h₂,h₃,h₄⟩
  refine ⟨{y : Tape | y a = true} ∩ {y | y b = true},?_,?_,ha,hb⟩
  · exact fun _ h => ⟨a,b,h.1,h.2,h₁,h₂,h₃,h₄⟩
  · have op (i : ℕ) : IsOpen {y : Tape | y i = true} := by
      exact (isOpen_discrete ({true} : Set Bool)).preimage
        (continuous_apply i : Continuous (fun y : Tape => y i))
    exact (op a).inter (op b)

/-- The outer index chooses a gap bound. The intersection uses countably many open tests. -/
theorem upper :
    locus = ⋃ M : ℕ, ⋂ N : ℕ, ⋂ z : ℤ, {x : Tape | window (ones x) (M+1) N z} := by
  ext x
  change HasBoundedGaps (D_A (ones x)) ↔ _
  rw [← tails_iff]
  simp only [UniformTails, mem_iUnion, mem_iInter, mem_ofPred_eq]
  constructor
  · rintro ⟨M,hM,h⟩
    exact ⟨M-1, by rwa [Nat.sub_add_cancel hM]⟩
  · rintro ⟨M,h⟩
    exact ⟨M+1,Nat.succ_pos _,h⟩

end Erdos332

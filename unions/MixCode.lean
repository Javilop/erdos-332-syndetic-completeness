import MixMain
import RadBridge

/-! Finite digit tests and the bridge from the ordinary representation of a natural number. -/
namespace Erdos332.DigitUnion
open Erdos332.Radix
open Erdos332.Orbit hiding circle
set_option autoImplicit false

structure Level (ι : Type) where
  b : ℕ
  E : ι → Finset ℕ
  two : 2 ≤ b
  zero : ∀ i, 0 ∈ E i
  bound : ∀ i a, a ∈ E i → a < b

variable {ι : Type}

def Level.hit (s : Level ι) (i j : ι) : Bool :=
  decide (∃ e ∈ s.E i, 0 < e ∧ e ∈ s.E j)

def Level.full (s : Level ι) (i j : ι) : Bool :=
  decide (∀ d ∈ Finset.range s.b, ∃ a ∈ s.E i, ∃ b ∈ s.E j,
    a=d+b ∨ s.b+a=d+b)

def Level.omitTop (s : Level ι) (i : ι) : Bool := decide (s.b-1 ∉ s.E i)

def build (s : ℕ → Level ι) : Family ι where
  base t := (s t).b
  digit i t := ↑((s t).E i)
  two t := (s t).two
  valid i t := ⟨(s t).zero i,fun h => (s t).bound i _ h⟩

variable (s : ℕ → Level ι)

theorem by_digits (x : ℕ) :
    x ∈ (build s).numbers ↔ ∃ i, ∀ n, (x/(build s).P n)%(s n).b ∈ (s n).E i := by
  apply exists_congr
  intro i
  rw [((build s).part i).digits_spec]
  apply forall_congr'
  intro n
  rw [(build s).sizes]
  rfl

theorem hit_spec (i j : ι) (n : ℕ) :
    (build s).common i j n ↔ (s n).hit i j = true := by
  simp only [Family.common,build,Finset.mem_coe,Level.hit,decide_eq_true_iff]
  exact ⟨fun ⟨a,h,hi,hj⟩ => ⟨a,hi,h,hj⟩,fun ⟨a,hi,h,hj⟩ => ⟨a,h,hi,hj⟩⟩

theorem full_spec (i j : ι) (n : ℕ) :
    (build s).coversAt i j n ↔ (s n).full i j = true := by
  rw [(build s).residue_test]
  simp only [build,Finset.mem_coe,Finset.mem_range,Level.full,decide_eq_true_iff]

theorem top_spec (i : ι) :
    (build s).thin i ↔ Often (fun n => (s n).omitTop i = true) := by
  simp only [Family.thin,build,Finset.mem_coe,Level.omitTop,decide_eq_true_iff]

theorem signal (i j : ι) :
    (build s).live i j ↔ Often (fun n => (s n).hit i j = true) := by
  unfold Family.live
  exact iff_of_eq (congrArg Often (funext fun n => propext (hit_spec s i j n)))

theorem digit_test [Fintype ι] (ht : ∀ i, Often (fun n => (s n).omitTop i = true)) :
    HasBoundedGaps (D_A (build s).numbers) ↔
    ∃ i j, Often (fun n => (s n).hit i j = true) ∧ Beyond (fun n => (s n).full i j = true) := by
  rw [(build s).decide_union (fun i => (top_spec s i).mpr (ht i))]
  apply exists_congr
  intro i
  apply exists_congr
  intro j
  rw [signal]
  exact and_congr_right (fun _ => iff_of_eq (congrArg Beyond (funext fun n =>
    propext (full_spec s i j n))))

end Erdos332.DigitUnion

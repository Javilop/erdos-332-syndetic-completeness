import Lacunary332
import Transfer332

/-!
A single bounded displacement of the triangular block walk satisfies
the gap-rise criterion, admits no regular two-progression certificate,
and admits infinitely many translates with pairwise finite intersections.
-/

namespace Erdos332.Rise.Packing

open Set (range mem_range_self)
open Separation
set_option autoImplicit false

/-- The bit depends only on the position within the block. The endpoint
shared with the next block is assigned position zero of that block. -/
def moved (i : ℕ) := seq i + bits (resets i).2

lemma moved_near : ∀ x ∈ range moved, ∃ y ∈ exampleSet, y ≤ x ∧ x ≤ y+1 := by
  rintro _ ⟨i,rfl⟩
  exact ⟨seq i,mem_range_self _,Nat.le_add_right _ _,Nat.add_le_add_left (bits_le _) _⟩

lemma moved_block {k j : ℕ} (hj : j ≤ k) :
    moved (tri k+j) = edge k + (tri j + bits j) := by
  rw [moved,block_eq k j (by omega),resets_block hj,Nat.add_assoc]

theorem moved_mono : StrictMono moved := by
  apply strictMono_nat_of_lt_succ
  intro i
  have he : seq (i+1) = seq i + ((resets i).2 + 1) := rfl
  have hbit : bits (resets i).2 ≤ (resets i).2 := by
    by_cases hz : (resets i).2 = 0
    · rw [hz,bits_zero]
    · have := bits_le (resets i).2
      omega
  unfold moved
  omega

lemma moved_gap (i : ℕ) :
    gap moved i ≤ gap seq i + 1 ∧ gap seq i ≤ gap moved i + 1 := by
  have := bits_le (resets i).2
  have := bits_le (resets (i+1)).2
  unfold gap moved
  omega

theorem moved_control : control (fun _ => 3) moved := by
  intro i
  change gap moved (i+1) ≤ gap moved i + 3
  have h₁ := (moved_gap (i+1)).1
  have h₂ := (moved_gap i).2
  have h₃ : gap seq (i+1) ≤ gap seq i + 1 := concrete_witness.2.1 i
  omega

theorem moved_returns : returns moved := by
  refine ⟨2,fun N => ⟨tri N,tri_mono.id_le _,?_⟩⟩
  have h := (moved_gap (tri N)).1
  rw [seq,copies_gap,resets_tri] at h
  exact h

lemma boundary (k : ℕ) : k ≤ gap moved (tri k+k) := by
  have h := (moved_gap (tri k+k)).2
  rw [seq,copies_gap,resets_block (le_refl k)] at h
  exact Nat.le_of_succ_le_succ h

theorem moved_unbounded : Unbounded (gap moved) := fun k => ⟨_,boundary k⟩

/-- A fixed positive recurrent difference comes from two positions
in one block. The cutoff is the start of block d+1. -/
theorem inside {d : ℕ} (hd : 0 < d) (h : (d : ℤ) ∈ D_A (range moved)) :
    ∃ m n, m < n ∧ tri n + bits n = tri m + bits m + d := by
  obtain ⟨_,_,⟨j,rfl⟩,⟨i,rfl⟩,_,hi,he⟩ :=
    (mem_iff _ _).mp h (moved (tri (d+1)))
  have hstart := moved_mono.le_iff_le.mp hi
  have hij := moved_mono.lt_iff_lt.mp (show moved i < moved j by omega)
  obtain ⟨k,t,ht,hpos⟩ := block_exists i
  have hk := block_le ht (hstart.trans hpos.le)
  have hj : j ≤ tri k+k := by
    by_contra hb
    have hu := moved_mono.monotone (show tri k+k+1 ≤ j by omega)
    have hl := moved_mono.monotone (show i ≤ tri k+k by omega)
    have hgap := boundary k
    unfold gap at hgap
    omega
  let s := j - tri k
  have hs : j = tri k+s := by unfold s; omega
  rw [hpos,moved_block ht,hs,moved_block (show s ≤ k by omega)] at he
  exact ⟨t,s,by omega,by omega⟩

/-- All sufficiently long blocks contain any two prescribed positions.
Thus the inclusion from the cutoff argument is an equivalence. -/
theorem recurring {m n : ℕ} (hmn : m < n) :
    ((tri n + bits n : ℕ) : ℤ) - (tri m + bits m : ℕ) ∈ D_A (range moved) := by
  apply (mem_iff _ _).mpr
  intro N
  let k := N+n
  have ht : N ≤ tri k := (show N ≤ k by unfold k; omega).trans (tri_mono.id_le _)
  have h1 := moved_mono.id_le (tri k+n)
  have h2 := moved_mono.id_le (tri k+m)
  refine ⟨moved (tri k+n),moved (tri k+m),mem_range_self _,mem_range_self _,
    (show N ≤ tri k+n by omega).trans h1,(show N ≤ tri k+m by omega).trans h2,?_⟩
  have hk : n ≤ k := Nat.le_add_left _ _
  rw [moved_block hk,moved_block (hmn.le.trans hk)]
  omega

def translations (i : ℕ) : ℤ := shifts i

theorem translations_mono : StrictMono translations := by
  intro i j h
  unfold translations
  exact_mod_cast shifts_mono h

lemma omit_pos {i j : ℕ} (h : i < j) : translations j - translations i ∉ D_A (range moved) := by
  intro hm
  have hs := shifts_mono h
  let d := shifts j - shifts i
  have hd : 0 < d := Nat.sub_pos_of_lt hs
  have he : (d : ℤ) = translations j - translations i := by
    unfold d translations
    omega
  rw [← he] at hm
  obtain ⟨m,n,hmn,heq⟩ := inside hd hm
  apply shifts_avoid m n hmn i j h
  unfold d at heq
  omega

theorem packing {i j : ℕ} (h : i ≠ j) :
    translations i - translations j ∉ D_A (range moved) := by
  rcases lt_or_gt_of_ne h with hlt | hgt
  · intro hm
    apply omit_pos hlt
    apply (mem_iff _ _).mpr
    intro N
    obtain ⟨x,y,hx,hy,h₁,h₂,he⟩ := (mem_iff _ _).mp hm N
    exact ⟨y,x,hy,hx,h₂,h₁,by omega⟩
  · exact omit_pos hgt

theorem recurring_iff {d : ℕ} (hd : 0 < d) :
    (d : ℤ) ∈ D_A (range moved) ↔
      ∃ m n, m < n ∧ tri n + bits n = tri m + bits m + d := by
  refine ⟨inside hd,?_⟩
  rintro ⟨m,n,hmn,he⟩
  have heq : (d : ℤ) = ((tri n + bits n : ℕ) : ℤ) - (tri m + bits m : ℕ) := by omega
  rw [heq]
  exact recurring hmn

/-- Finite packings of every requested size in the signed group. -/
theorem arbitrary_packing (K : ℕ) :
    ∃ S : Finset ℤ, S.card = K ∧
      ∀ f ∈ S, ∀ g ∈ S, f ≠ g → f-g ∉ D_A (range moved) := by
  refine ⟨(Finset.range K).image translations,?_,?_⟩
  · rw [Finset.card_image_of_injective _ translations_mono.injective, Finset.card_range]
  · intro f hf g hg hne
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hf
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hg
    exact packing (fun he => hne (congrArg translations he))

theorem moved_syndetic : HasBoundedGaps (D_A (range moved)) :=
  sufficient moved_mono moved_returns (C := 3) moved_control

theorem double_separation :
    ∃ a : ℕ → ℕ, StrictMono a ∧ control (fun _ => 3) a ∧ returns a ∧
      BanachZero (range a) ∧ Unbounded (gap a) ∧ HasBoundedGaps (D_A (range a)) ∧
      riseCondition (range a) ∧ ¬ Separation.Reference.sufficientCondition (range a) ∧
      ∃ F : ℕ → ℤ, StrictMono F ∧ ∀ i j, i ≠ j → F i - F j ∉ D_A (range a) :=
  ⟨moved,moved_mono,moved_control,moved_returns,sparse_near moved_near,moved_unbounded,
    moved_syndetic,⟨moved,3,moved_mono,rfl,moved_returns,moved_control⟩,excluded_near moved_near,
    translations,translations_mono,fun _ _ h => packing h⟩

end Erdos332.Rise.Packing

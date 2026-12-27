import Separation332
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Card

/-! The integer certificate of H residues hitting every window of length G
requires HG ≥ q. This does not require coprimality. -/

namespace Erdos332.Rise.Separation

open Set

theorem certificate_lower {H G : ℕ} {v q : ℤ} (hq : 0 < q)
    (h : ∀ t : ℤ, ∃ j : ℕ, j < H ∧ ∃ z : ℤ, t ≤ v * j + q * z ∧ v * j + q * z < t + G) :
    q ≤ (H:ℤ)*G := by
  have maps (t : Fin q.toNat) :
      ∃ p : Fin H × Fin G, ∃ z : ℤ, (t.val:ℤ) + p.2.val = v * p.1.val + q*z := by
    obtain ⟨j,hj,z,hl,hr⟩ := h t.val
    let r := v*j + q*z - t.val
    have hu : 0 ≤ r := by unfold r; omega
    refine ⟨(⟨j,hj⟩,⟨r.toNat,by unfold r; omega⟩),z,?_⟩
    change (t.val:ℤ) + ↑r.toNat = v*j + q*z
    rw [Int.toNat_of_nonneg hu]
    unfold r
    omega
  choose p z hp using maps
  have hinj : Function.Injective p := by
    intro i j heq
    have hi := hp i
    have hj := hp j
    rw [heq] at hi
    have hl := i.isLt
    have hr := j.isLt
    apply Fin.ext
    rcases lt_trichotomy (z i) (z j) with hh|hh|hh
    · have hlt := mul_le_mul_of_nonneg_left (show z i+1 ≤ z j by omega) hq.le
      rw [mul_add,mul_one] at hlt
      omega
    · rw [hh] at hi
      omega
    · have hlt := mul_le_mul_of_nonneg_left (show z j+1 ≤ z i by omega) hq.le
      rw [mul_add,mul_one] at hlt
      omega
  have hc := Fintype.card_le_of_injective p hinj
  rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,Fintype.card_fin] at hc
  have h' : (q.toNat : ℤ) ≤ (H:ℤ)*G := by exact_mod_cast hc
  simpa [Int.toNat_of_nonneg hq.le] using h'

theorem concrete_witness :
    StrictMono seq ∧ control (fun _ => 1) seq ∧ returns seq ∧
    BanachZero exampleSet ∧ Unbounded (gap seq) ∧ D_A exampleSet = univ := by
  let u := fun i : ℕ => i+1
  let a := copies u
  change StrictMono a ∧ control (fun _ => 1) a ∧ returns a ∧ BanachZero (range a) ∧
    Unbounded (gap a) ∧ D_A (range a) = univ
  have hu : StrictMono u := fun _ _ h => Nat.succ_lt_succ h
  have hp : ∀ i, 0 < u i := fun _ => Nat.succ_pos _
  have ha : StrictMono a := copies_mono hp
  have hall (m N : ℕ) : ∃ i ≥ N, gap a i = m+1 := by
    refine ⟨tri (m+N) + m, ?_, ?_⟩
    · have h : m+N ≤ tri (m+N) := tri_mono.id_le (m+N)
      omega
    · rw [show a = copies u from rfl, copies_gap, resets_block (Nat.le_add_right m N)]
  refine ⟨ha, copies_control hu (fun _ => le_rfl), copies_returns u,
    copies_sparse hu hp, fun m => ?_, ?_⟩
  · obtain ⟨i,_,h⟩ := hall m 0
    exact ⟨i,by omega⟩
  · apply Set.eq_univ_of_forall
    intro d
    apply (mem_iff _ _).mpr
    intro N
    by_cases hz : d = 0
    · exact ⟨a N,a N,mem_range_self _,mem_range_self _,ha.id_le _,ha.id_le _,by omega⟩
    obtain ⟨i,hi,hg⟩ := hall (d.natAbs-1) N
    unfold gap at hg
    have h1 := hi.trans (ha.id_le i)
    have h2 := h1.trans (ha.monotone (Nat.le_succ i))
    by_cases hs : 0 < d
    · exact ⟨a (i+1),a i,mem_range_self _,mem_range_self _,h2,h1,by omega⟩
    · exact ⟨a i,a (i+1),mem_range_self _,mem_range_self _,h1,h2,by omega⟩

end Erdos332.Rise.Separation

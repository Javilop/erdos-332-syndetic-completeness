import TailExact

namespace Erdos332.Quota.Law.Fixed.Inspection.Tail
set_option autoImplicit false

/-! The density bound for the old binary family, now in Lean.
One member already passes depth one on every window at the origin. -/
open Finset
open scoped Classical

theorem cube_jump (j r : ℕ) : anchor j + r^3 ≤ anchor (j+r) := by
  unfold anchor
  nlinarith [Nat.zero_le (j*j*r),Nat.zero_le (j*r*r),Nat.zero_le (j*r),Nat.zero_le (r*r)]

theorem thin_count (b : Tape) (u r : ℕ) :
    mass (traceSet b) u (r^3) ≤ 2*(r+1) := by
  have he : ∃ j, u ≤ anchor j := ⟨u,start_ge u⟩
  let j := Nat.find he
  let I := Ico (j-1) (j+r)
  let Y := I.image anchor ∪ I.image (fun i => anchor i + reach b i)
  have hc : I.card ≤ r+1 := by rw [show I = Ico (j-1) (j+r) from rfl,Nat.card_Ico];omega
  have hs : ((Ico u (u+r^3)).filter (· ∈ traceSet b)) ⊆ Y := by
    intro x hx
    obtain ⟨h0,i,hi⟩ := mem_filter.mp hx
    obtain ⟨hl,hu⟩ := mem_Ico.mp h0
    have h1 : anchor i ≤ x ∧ x < anchor (i+1) := by
      have := across i
      have := reach_small b i
      rcases hi with h|h <;> omega
    have h2 : j ≤ i+1 := Nat.find_min' he (by omega)
    have h3 : i < j+r := by
      by_contra! h
      have : u ≤ anchor j := Nat.find_spec he
      have := (cube_jump j r).trans (anchors.monotone h)
      omega
    have hh : i ∈ I := mem_Ico.mpr ⟨by omega,h3⟩
    exact mem_union.mpr (hi.imp (fun h => mem_image.mpr ⟨i,hh,h.symm⟩)
      (fun h => mem_image.mpr ⟨i,hh,h.symm⟩))
  apply (card_le_card hs).trans
  exact le_trans (card_union_le _ _)
    ((Nat.add_le_add (card_image_le.trans hc) (card_image_le.trans hc)).trans (by omega))

theorem null_trace (b : Tape) : ¬positive (traceSet b) := by
  rintro ⟨c,hc⟩
  obtain ⟨u,hu⟩ := hc ((2*c+2)^3)
  have hh := hu.trans (Nat.mul_le_mul_left c (thin_count b u (2*c+2)))
  nlinarith [Nat.zero_le (c^3),Nat.zero_le (c^2)]

def sample := traceSet (fun _ => true)

theorem sample_pass (R : ℕ) (hR : 0 < R) : inspect sample 1 R := by
  let b : Tape := fun _ => true
  have he (n : ℕ) : height b n = n := by
    induction n with
    | zero => rfl
    | succ n ih => rw [tick,ih];rfl
  have hu := early_full (b := b) hR le_rfl (he (spanTime R)).ge
  have hh := (tol_iff (by decide : 0 < 1) hR).mpr hu
  rw [← tol_trim] at hh
  exact (one _ _ hR).mpr ((tol_iff (by decide) hR).mp hh)

theorem sample_sparse :
    (¬positive sample) ∧ stable sample ∧ lifted sample ∧ D_A sample = Set.univ := by
  have hs : stable sample := ⟨1,1,sample_pass⟩
  have hw : exactWidth sample 1 := by
    apply frequent_stripe (by decide)
    intro k
    exact ⟨k+1,by omega,horizon (k+1),stripe_more
      (show trim sample (k+1) ⊆ sample from fun _ p => p.2)
      ((one _ _ (by omega)).mp (sample_pass (k+1) (by omega)))⟩
  refine ⟨null_trace _,hs,lift_stable hs,?_⟩
  ext d
  obtain ⟨z,hz,h1,h2⟩ := hw d
  exact iff_of_true ((show z = d by omega) ▸ hz) trivial

end Erdos332.Quota.Law.Fixed.Inspection.Tail

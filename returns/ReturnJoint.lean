import ReturnDelay

/-! The two metric alternatives are unfiltered shrinking target events.
Unlike a cross hit, neither involves the quadratic gate on ordinary visits. -/
namespace Erdos332.Returns
open Set Interlock Filter
set_option autoImplicit false

def Arc (α : ℝ) : Set ℤ := {d | Near (α*(d:ℝ)^2) (1/2) (1/16)}
def NoEdge (α : ℝ) : Prop :=
  ∀ d k : ℤ, |α*(d:ℝ)^2 - k - 1/2| ≠ (1:ℝ)/16

def Joint (q : ℕ → ℕ) (ρ : ℕ → ℝ) (α β : ℝ) : Prop :=
  ∀ d : ℤ, ∀ N : ℕ, ∃ j ≥ N, Primary q ρ α j ∧
    ∃ t : ℕ, (t:ℤ)-q j=d ∧ Near (β*t) 0 (ρ j)

def Rare (q : ℕ → ℕ) (ρ : ℕ → ℝ) (α β : ℝ) : Prop :=
  ∀ d : ℤ, ∀ᶠ j in atTop, Primary q ρ α (j+1) →
    ∀ t : ℕ, (t:ℤ)-q (j+1)=d → ¬Near (β*t) 0 (ρ j)

variable {q : ℕ → ℕ} {ρ : ℕ → ℝ} {α β : ℝ} {d : ℤ}

theorem reflected (α : ℝ) : Reflected (Arc α) := by
  intro d
  simp [Arc]

theorem arc_mem (c : Clock q) (e : Radii ρ) (ed : NoEdge α)
    (a : Across (Slow q ρ α) (Fast q ρ α β) d) : d ∈ Arc α := by
  obtain ⟨k,w⟩ := allowed c e a (show (1:ℝ)/16 < 1/4 by norm_num)
  change Near _ _ _
  refine ⟨k,?_⟩
  let x := α*(d:ℝ)^2
  change |x-k-1/2| < 1/4 at w
  change |x-k-1/2| < 1/16
  by_contra! h
  have l : (1:ℝ)/16 < |x-k-1/2| := lt_of_le_of_ne h (Ne.symm (ed d k))
  obtain ⟨m,u⟩ := allowed c e a l
  change |x-m-1/2| < |x-k-1/2| at u
  have g := u.trans w
  rw [abs_lt] at g w
  have d1 : (m:ℝ) < k+1 := by linarith
  have d2 : (k:ℝ) < m+1 := by linarith
  have d3 : m < k+1 := by exact_mod_cast d1
  have d4 : k < m+1 := by exact_mod_cast d2
  rw [show m=k by omega] at u
  exact lt_irrefl _ u

theorem take_gate {p t : ℕ} {s : ℝ} {m : ℤ}
    (hm : Near (α*p) 0 s) (hs : Near (α*(p:ℝ)^2) 0 s)
    (eq : (t:ℤ)-p=d)
    (sm : (2*|(d:ℝ)|+1)*s < 1/16-|α*(d:ℝ)^2-m-1/2|) :
    Near (α*(t:ℝ)^2) (1/2) (1/16) := by
  obtain ⟨k,u⟩ := hm
  obtain ⟨l,v⟩ := hs
  have et : (t:ℝ)=p+(d:ℝ) := by exact_mod_cast (show (t:ℤ)=p+d by omega)
  refine ⟨l+2*d*k+m,?_⟩
  have z := mul_le_mul_of_nonneg_left u.le (abs_nonneg (d:ℝ))
  rw [← abs_mul,abs_le] at z
  have w := abs_le.mp (le_refl |α*(d:ℝ)^2-m-1/2|)
  rw [abs_lt] at v ⊢
  rw [et]
  push_cast
  constructor <;> linarith only [v.1,v.2,w.1,w.2,z.1,z.2,sm]

theorem Joint.accept (g : Joint q ρ α β) (c : Clock q) (e : Radii ρ) (d : ℤ) :
    d ∈ Arc α → Across (Slow q ρ α) (Fast q ρ α β) d := by
  rintro ⟨m,hit⟩ N
  have small : Tendsto (fun j => (2*|(d:ℝ)|+1)*ρ j) atTop (nhds 0) := by
    simpa only [mul_zero] using e.2.2.const_mul (2*|(d:ℝ)|+1)
  have both := (c.2 d.natAbs).and (small.eventually (gt_mem_nhds (sub_pos.mpr hit)))
  obtain ⟨i,u⟩ := eventually_atTop.mp both
  obtain ⟨j,hj,b,t,eq,k,v⟩ := g d (i+N+d.natAbs+q 0)
  obtain ⟨gap,tiny⟩ := u j (by omega)
  have l : j ≤ q j := c.1.id_le j
  refine ⟨q j,⟨j,b,rfl⟩,t,⟨by omega,?_,take_gate b.1 b.2 eq tiny⟩,by omega,by omega,eq⟩
  intro a ha
  have le : a ≤ j := by
    by_contra! hh
    have := c.1.monotone (show j+1 ≤ a by omega)
    omega
  exact ⟨k,v.trans_le (e.2.1 le)⟩

theorem Joint.profile (g : Joint q ρ α β) (c : Clock q) (e : Radii ρ) (ed : NoEdge α) :
    Profile (Slow q ρ α) (Fast q ρ α β) (Arc α) :=
  fun d => ⟨arc_mem c e ed,g.accept c e d⟩

theorem Rare.obstruct (z : Rare q ρ α β) (c : Clock q) (e : Radii ρ) (ap : Aperiodic β)
    (h : ℕ) : ¬ HasBoundedGaps (D_A (Sample q ρ α β h)) := by
  rw [sample_eq]
  refine no_cross (slow_far c) (regular_far e ap) ?_ h
  intro d a
  obtain ⟨i,u⟩ := eventually_atTop.mp ((c.2 d.natAbs).and (z d))
  obtain ⟨_,⟨j,p,rfl⟩,t,w,l,_,eq⟩ := a (q (i+1))
  have big := c.1.le_iff_le.mp l
  cases j with
  | zero => omega
  | succ j =>
    obtain ⟨gap,r⟩ := u j (by omega)
    exact r p t eq (w.2.1 j (by omega))

theorem Joint.all_delays (g : Joint q ρ α β) (c : Clock q) (e : Radii ρ)
    (ed : NoEdge α) (ap : Aperiodic β) (h : ℕ) :
    Test (Sample q ρ α β h) ↔ Delay (Arc α) h := by
  rw [sample_eq]
  exact delay_iff (slow_far c) (regular_far e ap) (g.profile c e ed) (reflected α) h

end Erdos332.Returns

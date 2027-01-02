import ReturnParabola

/-! A condition on the orbit at clock times alone. No target is selected
using a difference set. The conclusion is membership in INTERLOCK. -/
namespace Erdos332.Returns
open Set Interlock Filter Topology
set_option autoImplicit false

variable {q : ℕ → ℕ} {ρ : ℕ → ℝ} {α β : ℝ} {d j : ℕ}

def Clock (q : ℕ → ℕ) : Prop :=
  StrictMono q ∧ ∀ d : ℕ, ∀ᶠ j in atTop, q j + d < q (j+1)

def Radii (ρ : ℕ → ℝ) : Prop :=
  (∀ j, 0 < ρ j) ∧ Antitone ρ ∧ Tendsto ρ atTop (𝓝 0)

/-- At the simultaneous returns of the first two coordinates to the origin,
the shrinking windows in the third coordinate visit every point. -/
def Sweeps (q : ℕ → ℕ) (ρ : ℕ → ℝ) (α β : ℝ) : Prop :=
  ∀ z : ℝ, ∀ N : ℕ, ∃ j ≥ N, Primary q ρ α j ∧ Near (β*q j) z (ρ j)

def Coupled (q : ℕ → ℕ) (ρ : ℕ → ℝ) (α β : ℝ) : Prop :=
  ∀ d N : ℕ, ∃ j ≥ N, Primary q ρ α j ∧ Near (β*((q j+d:ℕ):ℝ)) 0 (ρ j)

theorem Sweeps.coupled (s : Sweeps q ρ α β) : Coupled q ρ α β := by
  intro d N
  obtain ⟨i,l,p,k,v⟩ := s (-(β*d)) N
  refine ⟨i,l,p,k,?_⟩
  push_cast
  rwa [show β * ((q i:ℝ)+d) - k - 0 = β * q i - k - -(β * d) by ring]

theorem transfer (p : Primary q ρ α j)
    (w : Near (α*(d:ℝ)^2) (1/2) (1/18)) (tiny : (2*(d:ℝ)+1)*ρ j < 1/144) :
    Near (α*((q j+d:ℕ):ℝ)^2) (1/2) (1/16) := by
  obtain ⟨⟨k,x⟩,l,y⟩ := p
  obtain ⟨m,z⟩ := w
  refine ⟨l + 2*(d:ℤ)*k + m, ?_⟩
  rw [abs_lt] at x y z ⊢
  push_cast
  have a := mul_le_mul_of_nonneg_left x.1.le (Nat.cast_nonneg (α:=ℝ) d)
  have b := mul_le_mul_of_nonneg_left x.2.le (Nat.cast_nonneg (α:=ℝ) d)
  constructor <;> linarith only [a,b,y.1,y.2,z.1,z.2,tiny]

theorem places (c : Clock q) (e : Radii ρ) (s : Coupled q ρ α β)
    (w : Near (α*(d:ℝ)^2) (1/2) (1/18)) (N : ℕ) :
    ∃ j ≥ N, Primary q ρ α j ∧ Regular q ρ α β (q j + d) := by
  have small : Tendsto (fun j => (2*(d:ℝ)+1)*ρ j) atTop (𝓝 0) := by
    simpa using e.2.2.const_mul (2*(d:ℝ)+1)
  obtain ⟨i,hi⟩ := eventually_atTop.1
    ((c.2 d).and (small.eventually (gt_mem_nhds (show (0:ℝ) < 1/144 by norm_num))))
  obtain ⟨j,hj,p,k,b⟩ := s d (max i N)
  obtain ⟨gap,tiny⟩ := hi j (le_trans (le_max_left _ _) hj)
  refine ⟨j,le_trans (le_max_right _ _) hj,p,?_,?_,transfer p w tiny⟩
  · have := c.1.monotone (Nat.zero_le j)
    omega
  · intro l hl
    have lj : l ≤ j := by
      by_contra! h
      have := c.1.monotone (show j+1 ≤ l by omega)
      omega
    exact ⟨k,lt_of_lt_of_le b (e.2.1 lj)⟩

theorem grow (c : Clock q) (e : Radii ρ) (s : Coupled q ρ α β)
    (lo : 1/500 < α) (hi : α < 1/499) (h : ℕ) (delay : 300 ≤ h) :
    Grow (Sample q ρ α β h) h := by
  intro N
  refine ⟨N,le_rfl,?_⟩
  suffices ∀ r, Reach (Sample q ρ α β h) h N r from this N
  intro r
  induction r with
  | zero => exact .start
  | succ r ih =>
    obtain ⟨d,a,b,w⟩ := phase lo hi r
    obtain ⟨j,jN,p,u⟩ := places c e s w N
    have late : j ≤ q j := c.1.id_le j
    exact .push ih (advance (u:=q j) (v:=q j+d)
      (Or.inl ⟨j,p,Or.inl rfl⟩) (Or.inl ⟨j,p,Or.inr rfl⟩) (Or.inr u)
      (jN.trans late) (by omega) (by omega))

theorem sweep_passes (c : Clock q) (e : Radii ρ) (s : Sweeps q ρ α β)
    (lo : 1/500 < α) (hi : α < 1/499) (h : ℕ) (delay : 300 ≤ h) :
    Test (Sample q ρ α β h) ∧ Width (Sample q ρ α β h) h := by
  have g := grow c e s.coupled lo hi h delay
  exact ⟨⟨h,by omega,g⟩,g.width (by omega)⟩

end Erdos332.Returns

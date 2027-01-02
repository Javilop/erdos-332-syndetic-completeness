import ReturnSpectrum
import ReturnBudget

/-! No computation of the recurring differences or reverse characterization
is used to establish the positive result. -/
namespace Erdos332.Returns
open Set Interlock
set_option autoImplicit false

variable {q : ℕ → ℕ} {ρ : ℕ → ℝ} {a b : ℝ} {C h : ℕ}

theorem Sweeps.joint (s : Sweeps q ρ a b) (c : Clock q) : Joint q ρ a b := by
  intro d N
  obtain ⟨j,l,p,k,v⟩ := s (-(b*(d:ℝ))) (N+d.natAbs)
  have le : j ≤ q j := c.1.id_le j
  let t := ((q j:ℤ)+d).toNat
  have eq : (t:ℤ) = q j+d := by dsimp [t]; omega
  have et : (t:ℝ) = q j+d := by exact_mod_cast eq
  refine ⟨j,by omega,p,t,by omega,k,?_⟩
  rw [et,show b*((q j:ℝ)+d)-k-0=b*q j-k- -(b*(d:ℝ)) by ring]
  exact v

theorem Joint.direct (g : Joint q ρ a b) (c : Clock q) (e : Radii ρ) (ha : Band a)
    (l : 24 ≤ h) (u : h ≤ C) : Grow (Sample q ρ a b h) C := by
  rw [sample_eq]
  intro N
  refine ⟨N,le_rfl,?_⟩
  suffices ∀ r, Reach (Overlay (Slow q ρ a) (Fast q ρ a b) h) C N r from this N
  intro r
  induction r with
  | zero => exact .start
  | succ r ih =>
    obtain ⟨d,w,lo,hi⟩ := forty_seven ha ((r:ℤ)+1-h)
    refine .push ih (Channel.step ?_ u)
    by_cases v : (r:ℤ) < d
    · obtain ⟨p,hp,t,ht,x,y,z⟩ := g.accept c e d w N
      exact ⟨p,hp,t,ht,x,y,Or.inl (by omega)⟩
    obtain ⟨p,hp,t,ht,x,y,z⟩ := g.accept c e (-d) ((reflected a d).mp w) N
    exact ⟨p,hp,t,ht,x,y,Or.inr (by omega)⟩

theorem direct_test (s : Sweeps q ρ a b) (c : Clock q) (e : Radii ρ) (ha : Band a)
    (l : 24 ≤ h) :
    Test (Sample q ρ a b h) ∧ Width (Sample q ρ a b h) h ∧
      HasBoundedGaps (D_A (Sample q ρ a b h)) := by
  have g : Grow (Sample q ρ a b h) h := (s.joint c).direct c e ha l le_rfl
  have t : Test (Sample q ρ a b h) := ⟨h,by omega,g⟩
  exact ⟨t,g.width (by omega),t.sufficient⟩

end Erdos332.Returns

import OrbIslands
import OrbAnswer
namespace Erdos332.Orbit
open scoped Classical
set_option autoImplicit false

/-- Locations used in the EPAD example. The offset sequence below is
    an explicit choice of our own. -/
def site (i : ℕ) := 2^(i^2+10)
def schedule (i : ℕ) := (Nat.unpair i).1+1

theorem schedule_visits : visits schedule := by
  intro d hd t
  exact ⟨Nat.pair (d-1) t,Nat.right_le_pair ..,by
    simp only [schedule,Nat.unpair_pair]
    omega⟩

theorem site_gap {g : ℕ → ℕ} (hg : ∀ i, g i ≤ i+1) (i : ℕ) :
    site i + g i + i + 1 ≤ site (i+1) := by
  have lower (n : ℕ) : 2*n+2 ≤ 2^(n+2) := by
    induction n with
    | zero => decide
    | succ n ih =>
      rw [show n.succ+2=n+2+1 by omega,pow_succ]
      omega
  have hx : 2*i+2 ≤ site i := (lower i).trans (Nat.pow_le_pow_right (by decide)
    (show i + 2 ≤ i^2+10 by nlinarith))
  have hy : site i * 2 ≤ site (i+1) := by
    unfold site
    rw [←pow_succ]
    exact Nat.pow_le_pow_right (by decide) (by nlinarith)
  have := hg i
  omega

theorem sparse_circles {g : ℕ → ℕ} (hv : visits g) (hg : ∀ i, g i ≤ i+1) :
    ∀ h, test (bit (archipelago site g)) h 1 :=
  island_models (clear_islands hv (site_gap hg))

theorem worked : erdos_332.answer (archipelago site schedule) :=
  ⟨1,by decide,sparse_circles schedule_visits (fun i => Nat.succ_le_succ (Nat.unpair_left_le i))⟩

theorem all_lags (d : ℤ) : d ∈ D_A (archipelago site schedule) := by
  have h := (sharp _ _).mp (sparse_circles schedule_visits
    (fun i => Nat.succ_le_succ (Nat.unpair_left_le i)))
  obtain ⟨t,ht,hl,hr⟩ := h d
  rwa [show d=t by omega]

end Erdos332.Orbit

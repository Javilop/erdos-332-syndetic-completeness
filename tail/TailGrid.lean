import TailPeriodic
import TailThin

namespace Erdos332.Quota.Law.Fixed.Inspection.Tail
set_option autoImplicit false

/-! The reviewer's example. Period 21 fails consistently at
depth two and succeeds consistently at depth three. -/

variable {m R u : ℕ}

theorem grid_strip (hm : 0 < m) (hr : m ≤ R) :
    stripe (trim (grid m) R) (horizon R) R m := by
  let a := m * (R+1)
  let x (i : ℕ) := a*(i+1)
  have ha : R+1 ≤ a := Nat.le_mul_of_pos_left _ hm
  have hx (i : ℕ) : R < x i :=
    ha.trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos i))
  have hx' (i : ℕ) : m ∣ x i := dvd_mul_of_dvd_left (Nat.dvd_mul_right m _) _
  have bound : a*R + R < horizon R := by
    have hu : a ≤ R * (R+1) := Nat.mul_le_mul_right _ hr
    have := Nat.mul_le_mul_right R hu
    have : (R+2)^3 ≤ (spanTime R+2)^3 :=
      Nat.pow_le_pow_left (Nat.add_le_add_right (span_ge R) 2) _
    unfold horizon anchor
    nlinarith [Nat.zero_le (R^2)]
  refine ⟨x,⟨fun i hi => ⟨(hx i).le,?_,(hx i).le,hx' i⟩,?_⟩,?_⟩
  · have : x i ≤ a*R := Nat.mul_le_mul_left a (show i+1 ≤ R from hi)
    omega
  · intro i j hij hj
    have hv : x i + a ≤ x j := by
      unfold x
      rw [← Nat.mul_succ]
      exact Nat.mul_le_mul_left _ (by omega)
    omega
  intro z _
  obtain ⟨i,hi,hu,hd⟩ := multiple (u := z) hm le_rfl
  exact ⟨i,hi,hu,by have := hx i;omega,Nat.dvd_add (hx' i) hd⟩

theorem grid_depth {k : ℕ} (hm : 0 < m) (hk : m ≤ stairs (k+1)) (R : ℕ) :
    inspect (grid m) (k+1) R := by
  intro s hs
  have h1 := cost_mono (rising hs k (by omega))
  have h2 := (hs.2 k (by omega))
  have h3 : m ≤ priceAt (s k) := hk.trans h1
  exact ⟨k,by omega,bigger h3 (mono_stripe (grid_strip hm (h3.trans (h2.1.trans h2.2))) h2.2)⟩

theorem grid_three (R : ℕ) : inspect (grid 21) 3 R :=
  grid_depth (k := 2) (by decide) (by decide) R

theorem grid_two (h : 20 ≤ R) : ¬pass (grid 21) R := by
  have hg (x : ℕ) (hx : x ∈ grid 21) (y : ℕ) (hy : y ∈ grid 21) (hlt : x < y) : 21 ≤ y-x :=
    Nat.le_of_dvd (by omega) (Nat.dvd_sub hy hx)
  rw [← two]
  exact excluded (z := 0) (fun x hx y hy h => by have := hg x hx y hy h;omega)
    (fun x hx y hy h => by have := hg x hx y hy h;omega) h

def edited := grid 21 ∪ {1000,1001}

theorem example_trim (h : 1002 ≤ R) : ¬pass edited R := by
  have hh : ∀ i ≥ R, i < horizon R → (i ∈ edited ↔ i ∈ grid 21) := by
    intro i hi _
    simp [edited, show i ≠ 1000 by omega, show i ≠ 1001 by omega]
  exact mt (local_pass hh).mp (grid_two (by omega))

theorem example_three (h : 1002 ≤ R) : inspect edited 3 R := by
  have hh : trim edited R = trim (grid 21) R := by
    apply same_trim (t := R) _ le_rfl
    intro i hi
    simp [edited, show i ≠ 1000 by omega, show i ≠ 1001 by omega]
  unfold inspect
  rw [hh]
  exact grid_three _

end Erdos332.Quota.Law.Fixed.Inspection.Tail

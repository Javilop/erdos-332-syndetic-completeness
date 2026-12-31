import Patch

/-! Blocks with a leading ternary one and free zero-one digits in [p,n). -/
namespace Erdos332.Patch
open Set
open scoped Classical
noncomputable section
set_option autoImplicit false

def fan (p : ℕ) : ℕ → Set ℕ
  | 0 => {0}
  | n+1 => {a | ∃ b ∈ fan p n, a = b ∨ (p ≤ n ∧ a = 3^n+b)}

theorem startFan (p n : ℕ) : 0 ∈ fan p n := by
  induction n with
  | zero => simp [fan]
  | succ n ih => exact ⟨0,ih,Or.inl rfl⟩

theorem shortFan {p n x : ℕ} (h : x ∈ fan p n) : 2*x < 3^n := by
  induction n generalizing x with
  | zero => simp [fan] at h; simp [h]
  | succ n ih =>
    obtain ⟨y,hy,rfl | ⟨_,rfl⟩⟩ := h <;> rw [pow_succ] <;> have := ih hy <;> omega

theorem noFan {p n x : ℕ} (hle : n ≤ p) (h : x ∈ fan p n) : x = 0 := by
  induction n generalizing x with
  | zero => simpa [fan] using h
  | succ n ih =>
    obtain ⟨y,hy,rfl | ⟨_,rfl⟩⟩ := h
    · exact ih (by omega) hy
    · omega

theorem divFan {p n x : ℕ} (h : x ∈ fan p n) : 3^p ∣ x := by
  induction n generalizing x with
  | zero => simp [fan] at h; simp [h]
  | succ n ih =>
    obtain ⟨y,hy,rfl | ⟨hpn,rfl⟩⟩ := h
    · exact ih hy
    · exact Nat.dvd_add (pow_dvd_pow _ hpn) (ih hy)

/-- Replacing all digits below k leaves a legal block with the very
same upper digits. -/
theorem splitFan {p k n : ℕ} (hkn : k ≤ n) (x : ℕ) :
    x ∈ fan p n ↔ ∃ z ∈ fan (max p k) n, ∃ l ∈ fan p k, x = z+l := by
  induction n, hkn using Nat.le_induction generalizing x with
  | base =>
    constructor
    · exact fun h => ⟨0,startFan _ _,x,h,by omega⟩
    · rintro ⟨z,hz,l,hl,rfl⟩
      rwa [noFan (le_max_right _ _) hz,zero_add]
  | succ n hn ih =>
    constructor
    · rintro ⟨b,hb,hb'⟩
      obtain ⟨z,hz,l,hl,rfl⟩ := (ih b).mp hb
      rcases hb' with rfl | ⟨hp,rfl⟩
      · exact ⟨z,⟨z,hz,Or.inl rfl⟩,l,hl,rfl⟩
      · exact ⟨3^n+z,⟨z,hz,Or.inr ⟨max_le hp hn,rfl⟩⟩,l,hl,by omega⟩
    · rintro ⟨z,⟨b,hb,rfl | ⟨hp,rfl⟩⟩,l,hl,rfl⟩
      · exact ⟨z+l,(ih _).mpr ⟨z,hb,l,hl,rfl⟩,Or.inl rfl⟩
      · exact ⟨b+l,(ih _).mpr ⟨b,hb,l,hl,rfl⟩,Or.inr ⟨by omega,by omega⟩⟩

/-- Balanced ternary without division. -/
theorem realize {p n : ℕ} (hpn : p ≤ n) (d : ℤ)
    (div : (3:ℤ)^p ∣ d) (lo : -(3:ℤ)^n < 2*d) (hi : 2*d < (3:ℤ)^n) :
    ∃ a ∈ fan p n, ∃ b ∈ fan p n, (a:ℤ) - b = d := by
  induction n, hpn using Nat.le_induction generalizing d with
  | base =>
    refine ⟨0,startFan _ _,0,startFan _ _,?_⟩
    have hu : d = 0 := by
      by_contra hn
      have ha := Int.natAbs_dvd_natAbs.mpr div
      have hb := Nat.le_of_dvd (Int.natAbs_pos.mpr hn) ha
      rw [Int.natAbs_pow] at hb
      have hc : (3:ℤ)^p ≤ (d.natAbs:ℤ) := by
        simpa [Int.natAbs_pow] using (Int.ofNat_le.mpr hb)
      omega
    simp [hu]
  | succ n hn ih =>
    rw [pow_succ] at lo hi
    have dv : (3:ℤ)^p ∣ (3:ℤ)^n := pow_dvd_pow _ hn
    by_cases h : 2*d < (3:ℤ)^n
    · by_cases g : -(3:ℤ)^n < 2*d
      · obtain ⟨a,ha,b,hb,he⟩ := ih _ div g h
        exact ⟨a,⟨a,ha,Or.inl rfl⟩,b,⟨b,hb,Or.inl rfl⟩,he⟩
      have odd : Odd ((3:ℤ)^n) := (show Odd (3:ℤ) from ⟨1,by decide⟩).pow
      obtain ⟨u,hu⟩ := odd
      obtain ⟨a,ha,b,hb,he⟩ := ih (d+3^n) (Int.dvd_add div dv) (by omega) (by omega)
      refine ⟨a,⟨a,ha,Or.inl rfl⟩,3^n+b,⟨b,hb,Or.inr ⟨hn,rfl⟩⟩,?_⟩
      push_cast
      omega
    · have odd : Odd ((3:ℤ)^n) := (show Odd (3:ℤ) from ⟨1,by decide⟩).pow
      obtain ⟨u,hu⟩ := odd
      obtain ⟨a,ha,b,hb,he⟩ := ih (d-3^n) (Int.dvd_sub div dv) (by omega) (by omega)
      refine ⟨3^n+a,⟨a,ha,Or.inr ⟨hn,rfl⟩⟩,b,⟨b,hb,Or.inl rfl⟩,?_⟩
      push_cast
      omega

end
end Erdos332.Patch

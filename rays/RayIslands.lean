import RayScale

/-! No base expansion is used. Reading the row indexed by q samples the sites s(qt). -/
noncomputable section
namespace Erdos332.Rays
open Set
open scoped Classical
set_option autoImplicit false

def nearestError (x : ℝ) : ℝ := |x - (⌊x + 1/2⌋₊:ℝ)|

def islands (s : ℕ → ℕ) (α : ℝ) : Set ℕ :=
  {z | ∃ n : ℕ, 1 ≤ n ∧ (z = s n ∨ z = s n + ⌈(n:ℝ)*nearestError (α*n)⌉₊)}

def sites (s : ℕ → ℕ) : Table := fun q t => s (q*t) - t

theorem nearest {x : ℝ} {a : ℕ} (h : |x-a| < 1/2) :
    nearestError x = |x-a| := by
  obtain ⟨hl,hu⟩ := abs_lt.mp h
  have he : ⌊x+1/2⌋₊ = a := Nat.floor_eq_iff (by linarith [Nat.cast_nonneg (α := ℝ) a]) |>.mpr
    ⟨by linarith, by linarith⟩
  rw [nearestError,he]

theorem spread {α : ℝ} {p q h m t : ℕ} (hh : 0 < h) (hq : 16*h ≤ q)
    (hm : 32*h ≤ m) (ht : t ≤ h*m)
    (hs : ((q:ℝ)*|α*q-p|)*(m:ℝ)^2 ≤ 4) :
    ((↑(q*t):ℝ)*nearestError (α*↑(q*t))) = ((q:ℝ)*|α*q-p|)*(t:ℝ)^2 := by
  have hm1 : (1:ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
  have hc : (t:ℝ) ≤ (h:ℝ)*m := by exact_mod_cast ht
  have ha : (16:ℝ)*h ≤ q := by exact_mod_cast hq
  have h₁ : (16:ℝ)*t ≤ q*(m:ℝ)^2 := by
    have e₁ := mul_le_mul_of_nonneg_right ha (Nat.cast_nonneg (α := ℝ) m)
    have e₂ := mul_le_mul_of_nonneg_left (show (m:ℝ) ≤ (m:ℝ)^2 by nlinarith) (Nat.cast_nonneg (α := ℝ) q)
    linarith only [hc,e₁,e₂]
  have h₂ : (t:ℝ)*|α*q-p| < 1/2 := by
    linarith only [mul_le_mul_of_nonneg_right h₁ (abs_nonneg (α*q-p)),hs]
  have id : α*↑(q*t)-(↑(p*t):ℝ) = t*(α*q-p) := by push_cast; ring
  have lt : |α*↑(q*t)-(↑(p*t):ℝ)| < 1/2 := by
    rw [id,abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
    exact h₂
  rw [nearest lt,id,abs_mul,abs_of_nonneg (Nat.cast_nonneg _),Nat.cast_mul]
  ring

theorem islands_pass {s : ℕ → ℕ} (hs : ∀ n : ℕ, n ≤ s n) {α : ℝ}
    (ha : small α) : anchored (islands s α) (sites s) := by
  apply both
  intro h hh
  let M := 32*h
  have hM : 1 ≤ M := by unfold M; omega
  obtain ⟨p,q,hq,hq',he,hu⟩ := select ha (16*h)
    (show 0 < (M:ℝ)^2 by positivity)
  let δ : ℝ := (q:ℝ)*|α*q-p|
  have hδ : 0 < δ := mul_pos (by exact_mod_cast hq') he
  obtain ⟨m,hm,hl,hr⟩ := scale hM hδ hu
  have hm' : 32*h ≤ m := hm
  have base : ∀ t : ℕ, sites s q t + t = s (q*t) :=
    fun t => Nat.sub_add_cancel ((Nat.le_mul_of_pos_left t hq').trans (hs _))
  refine ⟨q,m,0,δ,le_rfl,hδ.le,by simpa using hl,by simpa using hr,hm',?_,?_,
    Or.inl ⟨0,by simp⟩⟩
  · intro t h₁ _
    refine ⟨q*t,Nat.mul_pos hq' h₁,Or.inl ?_⟩
    simp [mark,base]
  · intro t h₁ h₂
    refine ⟨q*t,Nat.mul_pos hq' h₁,Or.inr ?_⟩
    rw [mark,base,spread hh hq hm' h₂ hr]

theorem islands_full {s : ℕ → ℕ} (hs : ∀ n : ℕ, n ≤ s n) {α : ℝ}
    (ha : small α) : D_A (islands s α) = univ := all (islands_pass hs ha)

end Erdos332.Rays

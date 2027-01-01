import OrbColumns

namespace Erdos332.Orbit
open scoped Classical
set_option autoImplicit false

variable {s i j a b d : ℕ}

noncomputable def ink (s x y : ℕ) :=
  if special s x then
    if x < s then x
    else if x < 4*(s*s) then
      if y = 0 then (x-3*(s*s))/s else (x-3*(s*s))%s
    else (x-6*(s*s))/s
  else y

noncomputable def paint (s n : ℕ) :=
  ink s (n % stride s) ((n / stride s) % s)

theorem paint_period (s n : ℕ) (hs : 0 < s) : paint s (n+wheel s) = paint s n := by
  unfold paint wheel
  rw [Nat.add_mul_mod_self_left, Nat.add_mul_div_left _ _ (stride_pos hs),
      Nat.add_mod_right]

theorem pure_ink (hi : i < s) (h : a = i ∨ a = high s i) (y : ℕ) : ink s a y = i := by
  have hc : special s a := h.elim (fun h => Or.inl (h ▸ hi : a < s))
    fun h => Or.inr (Or.inr ⟨i,hi,h⟩)
  unfold ink
  rw [ite_eq_left hc]
  rcases h with rfl|rfl
  · rw [ite_eq_left hi]
  have := index_bounds hi
  rw [ite_eq_right (show ¬high s i < s by unfold high;omega),
      ite_eq_right (show ¬high s i < 4*(s*s) by unfold high;omega)]
  unfold high
  rw [Nat.add_sub_cancel_left, Nat.mul_div_cancel_left _ (by omega)]

theorem lane_ink (hi : i < s) (hj : j < s) (y : ℕ) :
    lane s i j < stride s ∧ ink s (lane s i j) y = if y = 0 then i else j := by
  have hs : 0 < s := by omega
  have hl := Nat.mul_le_mul_left s hi
  rw [Nat.mul_succ] at hl
  have := index_bounds hj
  have hu : 3*(s*s) ≤ lane s i j ∧ lane s i j < 4*(s*s) := by unfold lane;omega
  have ha : special s (lane s i j) := Or.inr (Or.inl hu)
  refine ⟨by unfold stride;omega,?_⟩
  unfold ink
  rw [ite_eq_left ha,ite_eq_right (show ¬lane s i j < s by omega),ite_eq_left hu.2,
    show lane s i j - 3*(s*s) = j+s*i by unfold lane;omega,
    Nat.add_mul_div_left _ _ hs,Nat.div_eq_of_lt hj,zero_add,
    Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hj]

theorem ink_lt (hs : 0 < s) (x y : ℕ) (hy : y < s) : ink s x y < s := by
  by_cases h : special s x
  · rcases h with h|h|⟨t,ht,he⟩
    · rwa [pure_ink h (Or.inl rfl)]
    · have h0 := Nat.le_mul_of_pos_left s hs
      unfold ink
      rw [ite_eq_left (show special s x from Or.inr (Or.inl h)),
          ite_eq_right (show ¬x < s by omega),ite_eq_left h.2]
      split
      · exact Nat.div_lt_of_lt_mul (by omega)
      exact Nat.mod_lt _ hs
    · rwa [pure_ink ht (Or.inr he)]
  rwa [ink, ite_eq_right h]

theorem paint_lt (hs : 0 < s) (n : ℕ) : paint s n < s :=
  ink_lt hs _ _ (Nat.mod_lt _ hs)

theorem slide (hs : 0 < s) (x j : ℕ) (hj : j < s) :
    ∃ r : ℕ, (x + r) % s = j := by
  refine ⟨s - x % s + j,?_⟩
  have := Nat.mod_lt x hs
  rw [← Nat.mod_add_mod,show x%s+(s-x%s+j) = j+s by omega, Nat.add_mod_right,
    Nat.mod_eq_of_lt hj]

theorem all_colours (hi : i < s) (hj : j < s) (hd : 0 < d) (hl : d < wheel s) :
    ∃ x, paint s x = i ∧ paint s (x+d) = j := by
  have hs : 0 < s := by omega
  have hp := stride_pos hs
  by_cases hz : d % stride s = 0
  · have hh : d / stride s < s := Nat.div_lt_of_lt_mul hl
    have hh' : d / stride s ≠ 0 := by
      have := Nat.mod_add_div d (stride s)
      intro he
      simp only [hz,he,mul_zero,add_zero] at this
      omega
    obtain ⟨ha,hb⟩ := lane_ink hi hj 0
    refine ⟨lane s i j,?_,?_⟩
    · rw [paint,Nat.mod_eq_of_lt ha,Nat.div_eq_of_lt ha,Nat.zero_mod,hb,ite_eq_left rfl]
    have he : lane s i j+d = lane s i j + stride s * (d / stride s) := by
      have := Nat.mod_add_div d (stride s)
      omega
    rw [paint,he,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt ha,Nat.add_mul_div_left _ _ hp,
        Nat.div_eq_of_lt ha,zero_add,Nat.mod_eq_of_lt hh,(lane_ink hi hj _).2,ite_eq_right hh']
  obtain ⟨c,hc,hm,hn⟩ := nonvertical hi hz
  obtain ⟨r,hr⟩ := slide hs ((c+d)/stride s) j hj
  refine ⟨c + stride s*r,?_,?_⟩
  · rw [paint,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hc,pure_ink hi hm]
  rw [add_right_comm,paint,Nat.add_mul_mod_self_left,Nat.add_mul_div_left _ _ hp,hr,
    ink, ite_eq_right hn]

end Erdos332.Orbit

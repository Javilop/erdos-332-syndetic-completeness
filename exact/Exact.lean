import Curves
import Mathlib.Analysis.Calculus.Deriv.MeanValue

namespace Erdos332.Exact
noncomputable section
set_option autoImplicit false
open Set Filter Topology

/-- kth forward difference of the real power at step h. -/
def diff (h c : ℝ) : ℕ → ℝ → ℝ
  | 0, x => x ^ c
  | k+1, x => diff h c k (x+h) - diff h c k x

def coeff (c : ℝ) : ℕ → ℝ
  | 0 => 1
  | k+1 => c * coeff (c-1) k

theorem coeff_ne {c : ℝ} (hc : ∀ i : ℕ, c ≠ i) (k : ℕ) :
    coeff c k ≠ 0 := by
  induction k generalizing c with
  | zero => simp [coeff]
  | succ k ih =>
    rw [coeff]
    refine mul_ne_zero (by simpa using hc 0) (ih ?_)
    intro i h
    apply hc (i+1)
    push_cast
    linarith

theorem diff_deriv (h c : ℝ) (hh : 0 ≤ h) (k : ℕ) (x : ℝ) (hx : 1 ≤ x) :
    HasDerivAt (diff h c k) (c * diff h (c-1) k x) x := by
  induction k generalizing x with
  | zero =>
    change HasDerivAt (fun z : ℝ => z ^ c) (c * x ^ (c-1)) x
    exact Real.hasDerivAt_rpow_const (Or.inl (by linarith))
  | succ k ih =>
    have h1 := (ih (x+h) (by linarith)).comp_add_const x h
    change HasDerivAt (fun z => diff h c k (z+h) - diff h c k z)
      (c * (diff h (c-1) k (x+h) - diff h (c-1) k x)) x
    rw [mul_sub]
    exact h1.fun_sub (ih x hx)

/-- Repeated mean value theorem. The intermediate point can depend on k. -/
theorem diff_value (k : ℕ) (c h x : ℝ) (hh : 0 ≤ h) (hx : 1 ≤ x) :
    ∃ z ∈ Icc x (x+k*h), diff h c k x = h^k * coeff c k * z^(c-k) := by
  induction k generalizing c x with
  | zero => exact ⟨x,by simp,by simp [diff,coeff]⟩
  | succ k ih =>
    obtain ⟨w,hw,e⟩ := Curve.midpoint (diff_deriv h c hh k) hx (show x ≤ x+h by linarith)
    obtain ⟨z,hz,f⟩ := ih (c-1) w (hx.trans hw.1)
    refine ⟨z,⟨hw.1.trans hz.1,?_⟩,?_⟩
    · push_cast
      linarith [hw.2,hz.2]
    · rw [diff, e, f, coeff, pow_succ]
      push_cast
      rw [show c-1-(k:ℝ) = c-(k+1:ℝ) by ring]
      ring

end
end Erdos332.Exact

namespace Erdos332.Exact
noncomputable section
set_option autoImplicit false
open Set Filter Topology

/-- Distance to the integers tends to zero. -/
def Near (f : ℕ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∃ z : ℤ, |f n - z| < ε

theorem Near.sub {f g : ℕ → ℝ} (hf : Near f) (hg : Near g) :
    Near (fun n => f n - g n) := by
  intro ε hε
  filter_upwards [hf (ε/2) (by linarith), hg (ε/2) (by linarith)] with n a b
  obtain ⟨i,hi⟩ := a
  obtain ⟨j,hj⟩ := b
  refine ⟨i-j,?_⟩
  push_cast
  rw [abs_lt]
  obtain ⟨_,_⟩ := abs_lt.mp hi
  obtain ⟨_,_⟩ := abs_lt.mp hj
  constructor <;> linarith

theorem Near.impossible {f : ℕ → ℝ} {w : ℝ} (hf : Near f) (hw : Tendsto f atTop (𝓝 w))
    (hw0 : w ≠ 0) (hw1 : |w| < 1) : False := by
  let e := min |w| (1-|w|) / 3
  have ep : 0 < e := by
    exact div_pos (lt_min (abs_pos.mpr hw0) (by linarith)) (by norm_num)
  obtain ⟨n,⟨z,hz⟩,ht⟩ := ((hf e ep).and (Metric.tendsto_nhds.mp hw e ep)).exists
  rw [Real.dist_eq] at ht
  have t : |w - z| < 2*e := by
    rw [abs_lt]
    obtain ⟨_,_⟩ := abs_lt.mp hz
    obtain ⟨_,_⟩ := abs_lt.mp ht
    constructor <;> linarith
  have e1 : 3*e ≤ 1 - |w| := by
    dsimp [e]
    linarith [min_le_right |w| (1-|w|)]
  have l : |(z:ℝ)| < 1 := by linarith [abs_sub_abs_le_abs_sub (z:ℝ) w, abs_sub_comm w (z:ℝ)]
  have a : |z| < 1 := by exact_mod_cast l
  have z0 : z = 0 := by obtain ⟨_,_⟩ := abs_lt.mp a; omega
  rw [z0, Int.cast_zero,sub_zero] at t
  dsimp [e] at t
  linarith [min_le_left |w| (1-|w|),abs_nonneg w]

/-- A rounding failure at real lag close to d forces a value close to an integer. -/
theorem round_failure {x y : ℝ} {d : ℤ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (miss : (⌈x⌉₊:ℤ) - ⌈y⌉₊ ≠ d) :
    ∃ z : ℤ, |x - z| ≤ |x-y-d| := by
  have xl := Nat.le_ceil x
  have xu := Nat.ceil_lt_add_one hx
  have yl := Nat.le_ceil y
  have yu := Nat.ceil_lt_add_one hy
  rcases lt_or_gt_of_ne miss with h|h
  · have u : (⌈x⌉₊:ℝ) - ⌈y⌉₊ + 1 ≤ d := by exact_mod_cast Int.add_one_le_of_lt h
    refine ⟨⌈x⌉₊,?_⟩
    push_cast
    rw [abs_of_nonpos (sub_nonpos.mpr xl)]
    linarith [neg_le_abs (x-y-d)]
  · have u : (d:ℝ) + 1 ≤ (⌈x⌉₊:ℝ) - ⌈y⌉₊ := by exact_mod_cast Int.add_one_le_of_lt h
    refine ⟨(⌈x⌉₊:ℤ)-1,?_⟩
    push_cast
    rw [abs_of_nonneg (by linarith : 0 ≤ x-((⌈x⌉₊:ℝ)-1))]
    linarith [le_abs_self (x-y-d)]

end
end Erdos332.Exact

namespace Erdos332.Exact
noncomputable section
set_option autoImplicit false
open Set Filter Topology

/-- If the values along a progression approach integers, so does its kth difference. -/
theorem diff_near (k : ℕ) {c : ℝ} (x p : ℕ → ℝ)
    (h : ∀ i : ℕ, i ≤ k → Near (fun n => (x n + i*p n)^c)) :
    Near (fun n => diff (p n) c k (x n)) := by
  induction k generalizing x with
  | zero =>
    simpa [diff] using h 0 le_rfl
  | succ k ih =>
    have u : Near (fun n => diff (p n) c k (x n+p n)) := by
      apply ih (fun n => x n+p n)
      intro i hi
      have hh := h (i+1) (by omega)
      convert hh using 1
      funext n
      push_cast
      congr 1
      ring
    exact u.sub (ih x (fun i hi => h i (by omega)))

/-- Failure to realise a prescribed integer by rounding is impossible when
the unrounded differences converge to it but a higher difference stays nonintegral. -/
theorem force (k : ℕ) (c : ℝ) (d : ℤ) (x p y q : ℕ → ℝ) {w : ℝ}
    (hw : w ≠ 0) (hw1 : |w| < 1)
    (dif : Tendsto (fun n => diff (p n) c k (x n)) atTop (𝓝 w))
    (xs : ∀ i : ℕ, Tendsto (fun n => x n + i*p n) atTop atTop)
    (ys : ∀ i : ℕ, Tendsto (fun n => y n + i*q n) atTop atTop)
    (lags : ∀ i : ℕ, Tendsto (fun n => (x n + i*p n)^c - (y n + i*q n)^c) atTop (𝓝 (d:ℝ)))
    (N : ℝ) :
    ∃ n i : ℕ, i ≤ k ∧ N ≤ x n + i*p n ∧ N ≤ y n + i*q n ∧
      (⌈(x n + i*p n)^c⌉₊:ℤ) - ⌈(y n + i*q n)^c⌉₊ = d := by
  by_contra! h
  refine Near.impossible (diff_near k x p ?_) dif hw hw1
  intro i hi ε ep
  filter_upwards [(xs i).eventually (eventually_ge_atTop (max N 0)),
    (ys i).eventually (eventually_ge_atTop (max N 0)), Metric.tendsto_nhds.mp (lags i) ε ep]
    with n a b l
  obtain ⟨an,ap⟩ := max_le_iff.mp a
  obtain ⟨bn,bp⟩ := max_le_iff.mp b
  obtain ⟨z,hz⟩ := round_failure (Real.rpow_nonneg ap c) (Real.rpow_nonneg bp c) (h n i hi an bn)
  rw [Real.dist_eq] at l
  exact ⟨z,hz.trans_lt l⟩

end
end Erdos332.Exact

namespace Erdos332.Exact
noncomputable section
set_option autoImplicit false
open Set Filter Topology

/-- Select intermediate points where the hypotheses apply. -/
theorem pick {P : ℕ → ℝ → Prop} (hp : ∀ᶠ n in atTop, ∃ z, P n z) :
    ∃ z : ℕ → ℝ, ∀ᶠ n in atTop, P n (z n) := by
  classical
  have a : ∀ n : ℕ, ∃ z, (∃ u, P n u) → P n z := by
    intro n
    by_cases h : ∃ u, P n u
    · exact ⟨h.choose,fun _ => h.choose_spec⟩
    · exact ⟨0,fun h' => (h h').elim⟩
  choose z hz using a
  exact ⟨z,hp.mono hz⟩

theorem grows {u X : ℕ → ℝ} {a : ℝ} (ha : 0 < a) (pos : ∀ n, 0 < X n)
    (top : Tendsto X atTop atTop) (hu : Tendsto (fun n => u n / X n) atTop (𝓝 a)) :
    Tendsto u atTop atTop := by
  exact (hu.pos_mul_atTop ha top).congr' (Eventually.of_forall fun n => div_mul_cancel₀ _ (pos n).ne')

theorem secant {x y : ℝ} (hx : 1 ≤ x) (hy : 1 ≤ y) (c : ℝ) :
    ∃ z ∈ Icc (min x y) (max x y), x^c - y^c = c*z^(c-1)*(x-y) := by
  have hd : ∀ t : ℝ, 1 ≤ t → HasDerivAt (fun u : ℝ => u^c) (c*t^(c-1)) t :=
    fun t ht => Real.hasDerivAt_rpow_const (.inl (by linarith))
  rcases le_total y x with h|h
  · rw [min_eq_right h, max_eq_left h]
    exact Curve.midpoint hd hy h
  · rw [min_eq_left h, max_eq_right h]
    obtain ⟨z,hz,e⟩ := Curve.midpoint hd hx h
    exact ⟨z,hz,by linarith⟩

theorem powered {x y X : ℕ → ℝ} {a c b : ℝ} (ha : 0 < a) (pos : ∀ n, 0 < X n)
    (top : Tendsto X atTop atTop)
    (hx : Tendsto (fun n => x n / X n) atTop (𝓝 a))
    (hy : Tendsto (fun n => y n / X n) atTop (𝓝 a))
    (d : Tendsto (fun n => (x n-y n)*(X n)^(c-1)) atTop (𝓝 b)) :
    Tendsto (fun n => (x n)^c - (y n)^c) atTop (𝓝 (c*a^(c-1)*b)) := by
  have xt := (grows ha pos top hx).eventually (eventually_ge_atTop 1)
  have yt := (grows ha pos top hy).eventually (eventually_ge_atTop 1)
  obtain ⟨z,hz⟩ := pick ((xt.and yt).mono (fun _ h => secant h.1 h.2 c))
  have zt : Tendsto (fun n => z n / X n) atTop (𝓝 a) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (show Tendsto (fun n => min (x n / X n) (y n / X n)) atTop (𝓝 a) by simpa using hx.min hy)
      (show Tendsto (fun n => max (x n / X n) (y n / X n)) atTop (𝓝 a) by simpa using hx.max hy)
    · filter_upwards [hz] with n h
      rw [min_div_div_right (pos n).le]
      exact div_le_div_of_nonneg_right h.1.1 (pos n).le
    · filter_upwards [hz] with n h
      rw [max_div_div_right (pos n).le]
      exact div_le_div_of_nonneg_right h.1.2 (pos n).le
  apply ((tendsto_const_nhds (x := c) |>.mul (zt.rpow_const (p := c-1) (.inl ha.ne'))).mul d).congr'
  filter_upwards [xt,yt,hz] with n h1 h2 h
  have z0 : 0 ≤ z n := le_trans (le_min (by linarith : 0 ≤ x n) (by linarith)) h.1.1
  rw [h.2,Real.div_rpow z0 (pos n).le]
  have np := (Real.rpow_pos_of_pos (pos n) (c-1)).ne'
  field_simp

end
end Erdos332.Exact

namespace Erdos332.Exact
noncomputable section
set_option autoImplicit false
open Set Filter Topology

/-- A rational rotation period q is short on the time scale X but long
on the derivative scale. The exponent balances the kth difference. -/
structure Clock (c α : ℝ) (k : ℕ) where
  X : ℕ → ℝ
  p : ℕ → ℝ
  q : ℕ → ℝ
  Xp : ∀ n, 0 < X n
  qp : ∀ n, 0 < q n
  ip : ∀ n, ∃ z : ℤ, p n = z
  iq : ∀ n, ∃ z : ℤ, q n = z
  top : Tendsto X atTop atTop
  qt : Tendsto q atTop atTop
  short : Tendsto (fun n => q n / X n) atTop (𝓝 0)
  long : Tendsto (fun n => (X n)^(c-1) / q n) atTop (𝓝 0)
  balance : ∀ n, q n ^ k * X n ^ (c-(k:ℝ)) = 1
  step : ∀ n, |p n - α*q n| * q n ≤ 1
  hit : ∀ n (t : ℝ), ∃ i j : ℤ, 0 ≤ (j:ℝ) ∧ (j:ℝ) < q n ∧
    |(i:ℝ) - (t + j*α)| * q n ≤ 2

theorem clock {c α : ℝ} (hi : Irrational α) (h1 : 1 < c) (h2 : c < 2) :
    ∃ k : ℕ, c < k ∧ Nonempty (Clock c α k) := by
  obtain ⟨k,kl⟩ := exists_nat_gt (c / (2-c))
  have kp : (0:ℝ) < k := lt_trans (div_pos (by linarith : 0 < c) (by linarith : 0 < 2-c)) kl
  have kk := (div_lt_iff₀ (by linarith : 0 < 2-c)).mp kl
  have ck : c < (k:ℝ) := by nlinarith
  let m := 1-c/k
  have m1 : c-1 < m := by
    have := (div_lt_iff₀ kp).mpr (show c < (2-c)*k by linarith)
    dsimp [m]
    linarith
  have m2 : m < 1 := by
    have := div_pos (by linarith : 0 < c) kp
    dsimp [m]
    linarith
  have mp : 0 < m := by linarith
  choose r hr approx using fun n : ℕ => Curve.large hi (n:ℝ)
  let q := fun n => ((r n).den:ℝ)
  let p := fun n => ((r n).num:ℝ)
  have qp : ∀ n, 0 < q n := fun n => by dsimp [q]; exact_mod_cast (r n).pos
  have qt : Tendsto q atTop atTop :=
    tendsto_atTop_mono (fun n => (hr n).le) tendsto_natCast_atTop_atTop
  let X := fun n => q n ^ m⁻¹
  have xp : ∀ n, 0 < X n := fun n => Real.rpow_pos_of_pos (qp n) _
  have top : Tendsto X atTop atTop := (tendsto_rpow_atTop (inv_pos.mpr mp)).comp qt
  have qm (n : ℕ) : X n ^ m = q n := by
    dsimp only [X]
    rw [← Real.rpow_mul (qp n).le,inv_mul_cancel₀ mp.ne',Real.rpow_one]
  refine ⟨k,ck,⟨⟨X,p,q,xp,qp,fun n => ⟨(r n).num,rfl⟩,
    fun n => ⟨((r n).den:ℤ),by simp [q]⟩,top,qt,?_,?_,?_,?_,?_⟩⟩⟩
  · have t := (tendsto_rpow_neg_atTop (show 0 < 1-m by linarith)).comp top
    apply t.congr'
    filter_upwards with n
    change X n ^ (-(1-m)) = _
    rw [neg_sub, Real.rpow_sub (xp n),Real.rpow_one,qm]
  · have t := (tendsto_rpow_neg_atTop (show 0 < m-(c-1) by linarith)).comp top
    apply t.congr'
    filter_upwards with n
    change X n ^ (-(m-(c-1))) = _
    rw [neg_sub, Real.rpow_sub (xp n),qm]
  · intro n
    have eq : m*k + (c-(k:ℝ)) = 0 := by
      dsimp [m]
      field_simp
      ring
    rw [← qm n, ← Real.rpow_mul_natCast (xp n).le, ← Real.rpow_add (xp n), eq, Real.rpow_zero]
  · intro n
    have h := (lt_div_iff₀ (pow_pos (qp n) 2)).mp (approx n)
    have pi : (r n:ℝ)*q n = p n := by
      rw [Rat.cast_def]; exact div_mul_cancel₀ _ (qp n).ne'
    rw [← pi, abs_sub_comm, ← sub_mul, abs_mul, abs_of_pos (qp n)]
    nlinarith
  · intro n t
    obtain ⟨j,hj,i,e⟩ := Curve.cover (r n) (approx n) t
    exact ⟨i,j,by positivity,by dsimp [q];exact_mod_cast hj,by push_cast;exact e.le⟩

end
end Erdos332.Exact

namespace Erdos332.Exact
noncomputable section
set_option autoImplicit false
open Set Filter Topology

/-- An approximation at order 1/q suffices below the scale q. -/
theorem controlled {f G q : ℕ → ℝ} {M : ℝ} (qp : ∀ n, 0 < q n)
    (gp : ∀ n, 0 < G n)
    (r : Tendsto (fun n => G n/q n) atTop (𝓝 0)) (e : ∀ n, |f n| * q n ≤ M) :
    Tendsto (fun n => f n*G n) atTop (𝓝 0) := by
  have t : Tendsto (fun n => M*(G n/q n)) atTop (𝓝 0) := by
    simpa using r.const_mul M
  have b (n : ℕ) : |f n*G n| ≤ M*(G n/q n) := by
    rw [abs_mul,abs_of_pos (gp n),← mul_div_assoc,le_div_iff₀ (qp n)]
    exact (by linarith [mul_le_mul_of_nonneg_right (e n) (gp n).le])
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le
    (by simpa using t.neg) t (fun n => (abs_le.mp (b n)).1) (fun n => (abs_le.mp (b n)).2)

theorem normalize {x y X : ℕ → ℝ} {a b c : ℝ} (h1 : 1 < c)
    (xp : ∀ n, 0 < X n) (top : Tendsto X atTop atTop)
    (yt : Tendsto (fun n => y n/X n) atTop (𝓝 a))
    (lag : Tendsto (fun n => (x n-y n)*X n^(c-1)) atTop (𝓝 b)) :
    Tendsto (fun n => x n/X n) atTop (𝓝 a) := by
  have t := (tendsto_rpow_atTop (show 0 < c-1 by linarith)).comp top
  have u : Tendsto (fun n => x n - y n) atTop (𝓝 0) := by
    apply (lag.div_atTop t).congr'
    exact Eventually.of_forall fun n => mul_div_cancel_right₀ _ (Real.rpow_pos_of_pos (xp n) _).ne'
  have w := (u.div_atTop top).add yt
  rw [zero_add] at w
  exact w.congr' (Eventually.of_forall fun n => by rw [← add_div,sub_add_cancel])

theorem drift {u v X : ℕ → ℝ} {a : ℝ} (ut : Tendsto (fun n => u n / X n) atTop (𝓝 a))
    (vt : Tendsto (fun n => v n / X n) atTop (𝓝 0)) (i : ℕ) :
    Tendsto (fun n => (u n + i*v n)/X n) atTop (𝓝 a) := by
  have w := ut.add (vt.const_mul (i:ℝ))
  rw [mul_zero,add_zero] at w
  apply w.congr'
  filter_upwards with n
  rw [add_div, mul_div_assoc]

end
end Erdos332.Exact

namespace Erdos332.Exact
noncomputable section
set_option autoImplicit false
open Set Filter Topology

variable {k : ℕ} {c α : ℝ} (C : Clock c α k)

theorem Clock.incr :
    Tendsto (fun n => (C.p n-α*C.q n)*C.X n^(c-1)) atTop (𝓝 0) :=
  controlled C.qp (fun n => Real.rpow_pos_of_pos (C.Xp n) _) C.long C.step

theorem Clock.ratio : Tendsto (fun n => C.p n / C.q n) atTop (𝓝 α) := by
  have t := controlled C.qp (fun n => inv_pos.mpr (C.qp n))
    (C.qt.inv_tendsto_atTop.div_atTop C.qt) C.step
  have v := t.add_const α
  rw [zero_add] at v
  apply v.congr'
  filter_upwards with n
  have e := (C.qp n).ne'
  field_simp
  ring

theorem Clock.pt : Tendsto (fun n => C.p n / C.X n) atTop (𝓝 0) := by
  have t := C.ratio.mul C.short
  rw [mul_zero] at t
  apply t.congr'
  filter_upwards with n
  rw [← mul_div_assoc, div_mul_cancel₀ _ (C.qp n).ne']

/-- Initial pairs near any prescribed macroscopic time a X, without
imposing a congruence on the integer powers. -/
theorem Clock.pair (ha : 0 < α) (β a b : ℝ) :
    ∃ x y : ℕ → ℝ, (∀ n, ∃ i : ℤ, x n = i) ∧ (∀ n, ∃ j : ℤ, y n = β+j*α) ∧
      Tendsto (fun n => y n/C.X n) atTop (𝓝 a) ∧
      Tendsto (fun n => (x n-y n)*C.X n^(c-1)) atTop (𝓝 b) := by
  choose m ml mu using fun n => Curve.first_time ha β (a*C.X n)
  let t (n : ℕ) := β + m n*α
  let G (n : ℕ) := C.X n^(c-1)
  have gp : ∀ n, 0 < G n := fun n => Real.rpow_pos_of_pos (C.Xp n) _
  choose i j jp jq e using fun n => C.hit n (t n + b/G n)
  let x (n : ℕ) := (i n : ℝ)
  let y (n : ℕ) := t n + j n*α
  refine ⟨x,y,fun n => ⟨i n,rfl⟩,fun n => ⟨m n+j n,?_⟩,?_,?_⟩
  · dsimp [y,t]
    push_cast
    ring
  · have u := ((tendsto_const_nhds (x := (1+α))).div_atTop C.top).add (C.short.mul_const α)
    have w := (tendsto_const_nhds (x := a)).add u
    rw [zero_mul, zero_add, add_zero] at w
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (tendsto_const_nhds (x := a)) w
    · filter_upwards with n
      apply (le_div_iff₀ (C.Xp n)).mpr
      dsimp [y,t]
      linarith [ml n,mul_nonneg (jp n) ha.le]
    · filter_upwards with n
      rw [div_mul_eq_mul_div,← add_div,div_le_iff₀ (C.Xp n), add_mul,
        div_mul_cancel₀ _ (C.Xp n).ne']
      dsimp [y,t]
      linarith [mu n,mul_lt_mul_of_pos_right (jq n) ha]
  · have z := controlled C.qp gp C.long e
    have w := z.add_const b
    rw [zero_add] at w
    apply w.congr'
    filter_upwards with n
    change ((i n:ℝ)-(t n+b/G n+j n*α))*G n+b = (x n-y n)*G n
    dsimp only [x,y]
    have g := (gp n).ne'
    field_simp
    ring

end
end Erdos332.Exact

namespace Erdos332.Exact
noncomputable section
set_option autoImplicit false
open Set Filter Topology

/-- At a suitable height, the limiting difference is nonzero and strictly between -1 and 1. -/
theorem tune {c α : ℝ} {k : ℕ} (h1 : 1 < c) (h2 : c < 2)
    (ck : c < k) (ha : 0 < α) :
    ∃ a : ℝ, 0 < a ∧ α^k * coeff c k * a^(c-k) ≠ 0 ∧
      |α^k * coeff c k * a^(c-k)| < 1 := by
  have hn : ∀ i : ℕ, c ≠ i := by
    intro i h
    have low : (1:ℝ) < i := by linarith
    have high : (i:ℝ) < 2 := by linarith
    have lo : 1 < i := by exact_mod_cast low
    have hi : i < 2 := by exact_mod_cast high
    omega
  have t := (tendsto_rpow_neg_atTop (sub_pos.mpr ck)).const_mul (α^k * coeff c k)
  rw [mul_zero] at t
  obtain ⟨a,ap,h⟩ := ((eventually_gt_atTop (0:ℝ)).and
    (Metric.tendsto_nhds.mp t 1 (by norm_num))).exists
  rw [Real.dist_eq, sub_zero,neg_sub] at h
  exact ⟨a,ap,mul_ne_zero (mul_ne_zero (pow_ne_zero _ ha.ne') (coeff_ne hn k))
    (Real.rpow_pos_of_pos ap _).ne',h⟩

theorem limit_diff {c α a : ℝ} {k : ℕ} {x : ℕ → ℝ} (C : Clock c α k)
    (ha : 0 < α) (ap : 0 < a)
    (xt : Tendsto (fun n => x n/C.X n) atTop (𝓝 a))
    (pq : Tendsto (fun n => C.p n/C.q n) atTop (𝓝 α))
    (px : Tendsto (fun n => C.p n/C.X n) atTop (𝓝 0)) :
    Tendsto (fun n => diff (C.p n) c k (x n)) atTop (𝓝 (α^k * coeff c k * a^(c-k))) := by
  have xh := (grows ap C.Xp C.top xt).eventually (eventually_ge_atTop 1)
  have ph := (grows ha C.qp C.qt pq).eventually (eventually_ge_atTop 0)
  obtain ⟨z,hz⟩ := pick ((ph.and xh).mono fun n e => diff_value k c _ _ e.1 e.2)
  have zt : Tendsto (fun n => z n/C.X n) atTop (𝓝 a) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' xt (drift xt px k)
    · exact hz.mono fun n h => div_le_div_of_nonneg_right h.1.1 (C.Xp n).le
    · exact hz.mono fun n h => div_le_div_of_nonneg_right h.1.2 (C.Xp n).le
  have zz := zt.rpow_const (p := c-k) (.inl ap.ne')
  apply (((pq.pow k).mul_const (coeff c k)).mul zz).congr'
  filter_upwards [xh,hz] with n hx h
  have z0 : 0 ≤ z n := le_trans (by linarith) h.1.1
  rw [h.2,div_pow,Real.div_rpow z0 (C.Xp n).le,div_mul_eq_mul_div,div_mul_div_comm,
    C.balance,div_one]

end
end Erdos332.Exact

namespace Erdos332.Exact
noncomputable section
set_option autoImplicit false
open Set Filter Topology

/-- Every integer occurs on arbitrarily late cross pairs of the two sequences. -/
theorem late {c α : ℝ} (h1 : 1 < c) (h2 : c < 2)
    (ha : 0 < α) (hi : Irrational α) (β : ℝ) (d : ℤ) (N : ℝ) :
    ∃ i j : ℤ, N ≤ (i:ℝ) ∧ N ≤ β + j*α ∧
      (⌈(i:ℝ)^c⌉₊:ℤ) - ⌈(β+j*α)^c⌉₊ = d := by
  obtain ⟨k,ck,⟨C⟩⟩ := clock hi h1 h2
  obtain ⟨a,ap,w,w1⟩ := tune h1 h2 ck ha
  let b := (d:ℝ) / (c*a^(c-1))
  obtain ⟨x,y,hx,hy,yt,lag⟩ := C.pair ha β a b
  have xt := normalize h1 C.Xp C.top yt lag
  let u := fun n => α*C.q n
  have ut : Tendsto (fun n => u n / C.X n) atTop (𝓝 0) := by
    simpa only [u, mul_div_assoc, mul_zero] using C.short.const_mul α
  have lags (i : ℕ) :
      Tendsto (fun n => (x n + i*C.p n)^c - (y n + i*u n)^c) atTop (𝓝 (d:ℝ)) := by
    have r : Tendsto (fun n => (x n+i*C.p n-(y n+i*u n))*C.X n^(c-1)) atTop (𝓝 b) := by
      have t := lag.add (C.incr.const_mul (i:ℝ))
      rw [mul_zero,add_zero] at t
      apply t.congr'
      filter_upwards with n
      dsimp only [u]
      ring
    have e := powered ap C.Xp C.top (drift xt C.pt i) (drift yt ut i) r
    have cp : 0 < c := by linarith
    have nn : c*a^(c-1) ≠ 0 := (mul_pos cp (Real.rpow_pos_of_pos ap _)).ne'
    rw [show c*a^(c-1)*b = d by exact mul_div_cancel₀ _ nn] at e
    exact e
  have delta := limit_diff C ha ap xt C.ratio C.pt
  obtain ⟨n,i,_,ha',hb',hd⟩ := force k c d x C.p y u w w1 delta
    (fun i => grows ap C.Xp C.top (drift xt C.pt i))
    (fun i => grows ap C.Xp C.top (drift yt ut i)) lags N
  obtain ⟨z,hz⟩ := hx n
  obtain ⟨r,hr⟩ := C.ip n
  obtain ⟨m,hm⟩ := hy n
  obtain ⟨s,hs⟩ := C.iq n
  have e1 : x n+i*C.p n = ((z+i*r:ℤ):ℝ) := by rw [hz,hr];push_cast;rfl
  have e2 : y n+i*u n = β+((m+i*s:ℤ):ℝ)*α := by
    dsimp only [u]
    rw [hm,hs]
    push_cast
    ring
  rw [e1,e2] at hd
  rw [e1] at ha'
  rw [e2] at hb'
  exact ⟨_,_,ha',hb',hd⟩

/-- A sufficient condition on an arbitrary subset of the naturals. -/
def Tail (A : Set ℕ) (c α β : ℝ) : Prop :=
  ∃ U : ℝ, ∀ t : ℝ, U ≤ t → Curve.Times α β t → ⌈t^c⌉₊ ∈ A

theorem all_lags {A : Set ℕ} {c α β : ℝ} (h1 : 1 < c) (h2 : c < 2)
    (ha : 0 < α) (hi : Irrational α) (h : Tail A c α β) : D_A A = univ := by
  obtain ⟨U,hU⟩ := h
  apply eq_univ_of_forall
  intro d
  rw [mem_iff]
  intro N
  let H := max U (max 1 (N:ℝ))
  have ok (t : ℝ) (ht : H ≤ t) (tt : Curve.Times α β t) :
      ⌈t^c⌉₊ ∈ A ∧ N ≤ ⌈t^c⌉₊ := by
    obtain ⟨hu,hh⟩ := max_le_iff.mp ht
    obtain ⟨t1,tn⟩ := max_le_iff.mp hh
    have tc : t ≤ t^c := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le t1 h1.le
    exact ⟨hU t hu tt,Nat.cast_le.mp (tn.trans (tc.trans (Nat.le_ceil _)))⟩
  obtain ⟨i,j,hi',hj,e⟩ := late h1 h2 ha hi β d H
  obtain ⟨a,l⟩ := ok _ hi' (.inl ⟨i,rfl⟩)
  obtain ⟨b,r⟩ := ok _ hj (.inr ⟨j,rfl⟩)
  exact ⟨_,_,a,b,l,r,e⟩

theorem powers_univ {c α : ℝ} (β : ℝ) (h1 : 1 < c) (h2 : c < 2)
    (ha : 0 < α) (hi : Irrational α) : D_A (Curve.Sequence c α β) = univ :=
  all_lags h1 h2 ha hi ⟨1,fun t ht tt => ⟨t,ht,tt,rfl⟩⟩

end
end Erdos332.Exact

namespace Erdos332.Exact
noncomputable section
set_option autoImplicit false
open Set Filter Topology

/-- In a rational sampling the two times of any bounded recurring
difference eventually agree. A single ceiling then forces equality. -/
theorem powers_zero {c : ℝ} (β : ℝ) (h1 : 1 < c) (r : ℚ) :
    D_A (Curve.Sequence c r β) = {0} := by
  ext d
  rw [mem_singleton_iff,mem_iff]
  constructor
  · intro hd
    by_contra hn
    obtain ⟨e,ep,sep⟩ := Curve.separated r β
    let M := (|(d:ℝ)|+2)/e
    have mp : 0 < M := by dsimp [M]; positivity
    have me : M*e = |(d:ℝ)|+2 := div_mul_cancel₀ _ ep.ne'
    obtain ⟨u,hu⟩ := Curve.power_steep h1 M
    obtain ⟨N,hN⟩ := exists_nat_gt (u^c+1)
    have bound (z : ℝ) (z1 : 1 ≤ z) (n : N ≤ ⌈z^c⌉₊) :
        u ≤ z ∧ z^c ≤ (⌈z^c⌉₊:ℝ) ∧ (⌈z^c⌉₊:ℝ) ≤ z^c + 1 := by
      obtain ⟨l,h⟩ := Curve.rounded (c := c) z1
      refine ⟨?_,l,h⟩
      by_contra! p
      have le := Real.rpow_le_rpow (by linarith : 0 ≤ z) p.le (show 0 ≤ c by linarith)
      linarith [show (N:ℝ) ≤ ⌈z^c⌉₊ by exact_mod_cast n]
    obtain ⟨_,_,⟨x,x1,tx,rfl⟩,⟨y,y1,ty,rfl⟩,nx,ny,de⟩ := hd N
    obtain ⟨xu,xl,xr⟩ := bound x x1 nx
    obtain ⟨yu,yl,yr⟩ := bound y y1 ny
    have diff : (⌈x^c⌉₊:ℝ)-⌈y^c⌉₊ = d := by exact_mod_cast de
    rcases lt_trichotomy x y with h|h|h
    · linarith [hu x y xu h.le, mul_le_mul_of_nonneg_left (sep x y tx ty h) mp.le,
        neg_le_abs (d:ℝ)]
    · subst y
      simp only [sub_self] at de
      exact hn de.symm
    · linarith [hu y x yu h.le, mul_le_mul_of_nonneg_left (sep y x ty tx h) mp.le,
        le_abs_self (d:ℝ)]
  · rintro rfl N
    let x := ((N:ℝ)+1)
    have x1 : 1 ≤ x := by dsimp [x];simp
    have xc : x ≤ x^c := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le x1 h1.le
    have h : N ≤ ⌈x^c⌉₊ := Nat.cast_le.mp
      ((le_trans (by dsimp [x];linarith : (N:ℝ) ≤ x) xc).trans (Nat.le_ceil _))
    have p : ⌈x^c⌉₊ ∈ Curve.Sequence c r β := ⟨x,x1,.inl ⟨N+1,by simp [x]⟩,rfl⟩
    exact ⟨_,_,p,p,h,h,sub_self _⟩

end
end Erdos332.Exact

namespace Erdos332.Exact
noncomputable section
set_option autoImplicit false
open Set Filter Topology

open scoped Classical

/-- A sharp dichotomy for the two grids, at all phases. -/
theorem dichotomy {c α : ℝ} (β : ℝ) (h1 : 1 < c) (h2 : c < 2) (ha : 0 < α) :
    D_A (Curve.Sequence c α β) = if Irrational α then univ else {0} := by
  split
  next h => exact powers_univ β h1 h2 ha h
  next h =>
    have : ∃ r : ℚ, (r:ℝ) = α := by
      by_contra denial
      exact h (show Irrational α from denial)
    obtain ⟨r,rfl⟩ := this
    exact powers_zero β h1 r

def erdos_332.answer (A : Set ℕ) : Prop :=
  ∃ c α β : ℝ, 1 < c ∧ c < 2 ∧ 0 < α ∧ Irrational α ∧ Tail A c α β

/-- Sufficient condition in the main catalogue signature, with width one. -/
theorem erdos_332 (A : Set ℕ) : erdos_332.answer A → HasBoundedGaps (D_A A) := by
  rintro ⟨c,α,β,h1,h2,ha,hi,ht⟩
  rw [all_lags h1 h2 ha hi ht]
  exact ⟨1,by decide,fun z => ⟨z,mem_univ _,le_rfl,by omega⟩⟩

end
end Erdos332.Exact

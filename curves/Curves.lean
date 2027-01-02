import Criterion
import Mathlib.NumberTheory.DiophantineApproximation.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.GCongr
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

namespace Erdos332.Curve
noncomputable section
set_option autoImplicit false
open Set

/-- All residues are hit. The residue to hit need not be positive. -/
theorem residue (r : ℚ) (m : ℤ) :
    ∃ j : ℕ, j < r.den ∧ ∃ k : ℤ, k * r.den - (j:ℤ) * r.num = m := by
  obtain ⟨u,v,bez⟩ := r.isCoprime_num_den
  have pos : 0 < (r.den : ℤ) := by exact_mod_cast r.pos
  let a := -(m*u)
  have ja := Int.emod_nonneg a pos.ne'
  have jb := Int.emod_lt_of_pos a pos
  refine ⟨(a % (r.den:ℤ)).toNat, by omega, m*v - a / (r.den:ℤ) * r.num, ?_⟩
  rw [Int.toNat_of_nonneg ja, eq_sub_of_add_eq (Int.emod_add_mul_ediv a (r.den:ℤ))]
  dsimp [a]
  linear_combination m * bez

theorem large {α : ℝ} (hi : Irrational α) (X : ℝ) :
    ∃ r : ℚ, X < (r.den : ℝ) ∧ |α - r| < 1 / (r.den : ℝ)^2 := by
  obtain ⟨N,hN⟩ := exists_nat_gt X
  let F (d : ℕ) := (Icc ⌊(α-1)*d⌋ ⌈(α+1)*d⌉ : Set ℤ)
  let pair (z : ℤ) (d : ℕ) := (z : ℚ) / d
  have hfin : (⋃ d ∈ Iic N, (fun z => pair z d) '' F d).Finite :=
    (finite_Iic N).biUnion fun d _ => (finite_Icc _ _).image _
  obtain ⟨r, hr,hn⟩ :=
    (Real.infinite_rat_abs_sub_lt_one_div_den_sq_of_irrational hi).exists_notMem_finite hfin
  change |α - r| < 1 / (r.den : ℝ)^2 at hr
  refine ⟨r,?_,hr⟩
  by_contra! h
  have h0 : (1:ℝ) ≤ r.den := by exact_mod_cast r.pos
  have h1 : 1 / (r.den:ℝ)^2 ≤ 1 := by rw [div_le_iff₀ (by positivity)]; nlinarith
  obtain ⟨l,u⟩ := abs_lt.mp (hr.trans_le h1)
  have hr' : (r:ℝ) * r.den = r.num := by
    rw [Rat.cast_def, div_mul_cancel₀ _ (by positivity)]
  apply hn
  refine mem_biUnion (show r.den ∈ Iic N from Nat.cast_le.mp (h.trans hN.le)) ?_
  refine ⟨r.num,⟨?_,?_⟩,Rat.num_div_den r⟩
  · apply (Int.cast_le (R := ℝ)).mp
    exact (Int.floor_le _).trans (by nlinarith)
  · apply (Int.cast_le (R := ℝ)).mp
    exact le_trans (by nlinarith) (Int.le_ceil _)

/-- One complete period of a reduced approximant works for all shifts. -/
theorem cover {α : ℝ} (r : ℚ) (good : |α - r| < 1 / (r.den : ℝ)^2) (t : ℝ) :
    ∃ j : ℕ, j < r.den ∧ ∃ k : ℤ, |(k:ℝ) - (t + j*α)| * r.den < 2 := by
  have d0 : 0 < (r.den:ℝ) := by exact_mod_cast r.pos
  obtain ⟨j,hj,k,hk⟩ := residue r ⌊t*r.den⌋
  have e : (k:ℝ) * r.den - (j:ℝ)*r.num = (⌊t*r.den⌋:ℝ) := by exact_mod_cast hk
  have jq : (j:ℝ) < r.den := by exact_mod_cast hj
  have ca : (r:ℝ) * r.den = r.num := by rw [Rat.cast_def, div_mul_cancel₀ _ d0.ne']
  have gap : |(j:ℝ)*(α-r)*r.den| < 1 := by
    rw [abs_mul,abs_mul,abs_of_pos d0,abs_of_nonneg (Nat.cast_nonneg j)]
    have hh := (lt_div_iff₀ (by positivity : 0 < (r.den:ℝ)^2)).mp good
    calc
      _ ≤ (r.den:ℝ) * |α-r| * r.den := by gcongr
      _ < 1 := by linarith
  refine ⟨j,hj,k,?_⟩
  rw [← abs_of_pos d0, ← abs_mul, abs_lt]
  obtain ⟨gn,gp⟩ := abs_lt.mp gap
  constructor <;> linarith [congrArg (fun x : ℝ => (j:ℝ)*x) ca, Int.floor_le (t*r.den),
      Int.lt_floor_add_one (t*r.den)]

end
end Erdos332.Curve

namespace Erdos332.Curve
noncomputable section
set_option autoImplicit false
open Set

/-- One observation. The height is rounded or moved to the right by at most B. -/
def Hit (A : Set ℕ) (B N : ℕ) (F : ℝ → ℝ) (x : ℝ) : Prop :=
  ∃ a : ℕ, a ∈ A ∧ N ≤ a ∧ F x ≤ a ∧ (a:ℝ) ≤ F x + B

/-- All secants have slope within 1/H in relative error of v. -/
def Flat (F : ℝ → ℝ) (u w v H : ℝ) : Prop :=
  ∀ x ∈ Icc u w, ∀ y ∈ Icc u w,
    H * |F x - F y - v*(x-y)| ≤ v * |x-y|

/-- A finite fit of two equally spaced samplings to a common change of scale.
Only the values at the finitely many sampling times matter, by linear interpolation. -/
def Fits (A : Set ℕ) (B : ℕ) : Prop :=
  ∀ (H : ℝ), 1 ≤ H → ∀ N : ℕ, ∃ (F : ℝ → ℝ) (t α v : ℝ) (r : ℚ),
    0 < α ∧ H ≤ v ∧ 32*v ≤ r.den ∧ |α - r| < 1 / (r.den : ℝ)^2 ∧
    Flat F (t-1) (t + r.den*α + 1) v H ∧
    (∀ k : ℤ, (k:ℝ) ∈ Icc (t-1) (t + r.den*α + 1) → Hit A B N F k) ∧
    ∀ j : ℕ, j < r.den → Hit A B N F (t + j*α)

variable {A : Set ℕ} {B : ℕ}

/-- The shift t is arbitrary and can be large. -/
theorem find_pair (h : Fits A B) (N : ℕ) (d : ℝ) :
    ∃ a b : ℕ, a ∈ A ∧ b ∈ A ∧ N ≤ a ∧ N ≤ b ∧
      |(a:ℝ) - b - d| < (B:ℝ) + 1/2 := by
  let H := 8*(|d|+1)
  have H1 : 1 ≤ H := by unfold H; linarith [abs_nonneg d]
  obtain ⟨F,t,α,v,r,ha,hv,hq,hr,flat,hx,hy⟩ := h H H1 N
  have v0 : 0 < v := by linarith
  obtain ⟨j,hj,k,hk⟩ := cover r hr (t + d/v)
  let y := t + (j:ℝ)*α
  have small : |v*((k:ℝ)-y) - d| < 1/16 := by
    have e : v*((k:ℝ)-y) - d = v*((k:ℝ)-(t+d/v+j*α)) := by
      unfold y
      field_simp
      ring
    rw [e, abs_mul,abs_of_pos v0]
    nlinarith [mul_le_mul_of_nonneg_left hq (abs_nonneg ((k:ℝ)-(t+d/v+j*α)))]
  have dy : v * |(k:ℝ)-y| < |d| + 1 := by
    rw [← abs_of_pos v0, ← abs_mul, abs_lt]
    obtain ⟨a,b⟩ := abs_lt.mp small
    constructor <;> linarith [le_abs_self d, neg_le_abs d]
  have near : |(k:ℝ)-y| < 1 := by
    have vd : |d| + 1 ≤ v := by unfold H at hv; linarith [abs_nonneg d]
    exact (mul_lt_mul_iff_right₀ v0).mp (by linarith)
  have yl : t ≤ y := by unfold y; exact le_add_of_nonneg_right (by positivity)
  have yu : y ≤ t + r.den*α := by unfold y; gcongr
  have hk' : (k:ℝ) ∈ Icc (t-1) (t + r.den*α + 1) := by
    obtain ⟨l,u⟩ := abs_lt.mp near
    exact ⟨by linarith, by linarith⟩
  have bend := flat k hk' y ⟨by linarith,by linarith⟩
  have dev : |F k - F y - v*((k:ℝ)-y)| < 1/8 := by
    exact (mul_lt_mul_iff_right₀ (show 0 < H by linarith)).mp (by unfold H at bend ⊢; linarith)
  obtain ⟨a,ma,na,la,ua⟩ := hx k hk'
  obtain ⟨b,mb,nb,lb,ub⟩ := hy j hj
  change F y ≤ b at lb
  change (b:ℝ) ≤ F y + B at ub
  refine ⟨a,b,ma,mb,na,nb,abs_lt.mpr ?_⟩
  obtain ⟨sl,su⟩ := abs_lt.mp small
  obtain ⟨dl,du⟩ := abs_lt.mp dev
  constructor <;> linarith

theorem in_tail (h : Fits A B) (N : ℕ) (z : ℤ) :
    window A (2*B) N z := by
  obtain ⟨a,b,ma,mb,na,nb,hb⟩ := find_pair h N ((z:ℝ)+B-1/2)
  obtain ⟨l,u⟩ := abs_lt.mp hb
  have one : (z:ℝ)-1 < (a:ℝ)-b := by linarith
  have two : (a:ℝ)-b < (z:ℝ)+ 2*B := by linarith
  have l' : z-1 < (a:ℤ)-b := by exact_mod_cast one
  have u' : (a:ℤ)-b < z+2*(B:ℤ) := by exact_mod_cast two
  exact ⟨a,b,ma,mb,na,nb,by omega,by omega⟩

def Wide (A : Set ℕ) (W : ℕ) : Prop :=
  ∀ z : ℤ, ∃ d ∈ D_A A, z ≤ d ∧ d < z + (W:ℤ)

theorem fits_width (h : Fits A B) : Wide A (2*B) := by
  intro z
  by_contra denial
  have small : ∀ d ∈ Ico z (z+((2*B:ℕ):ℤ)), (witnesses A d).Finite := by
    intro d hd
    by_contra hn
    exact denial ⟨d,hn,hd.1,hd.2⟩
  obtain ⟨M,hM⟩ := (((finite_Ico z _).biUnion small).image Prod.fst).bddAbove
  obtain ⟨x,y,hx,hy,xn,_,lo,hi⟩ := in_tail h (M+1) z
  have : x ≤ M := hM ⟨(x,y),mem_biUnion ⟨lo,hi⟩ ⟨hx,hy,rfl⟩,rfl⟩
  omega

def erdos_332.answer (A : Set ℕ) : Prop := ∃ B : ℕ, 0 < B ∧ Fits A B

theorem erdos_332 (A : Set ℕ) : erdos_332.answer A → HasBoundedGaps (D_A A) := by
  rintro ⟨B,hB,h⟩
  exact ⟨2*B,by omega, fits_width h⟩

end
end Erdos332.Curve

namespace Erdos332.Curve
noncomputable section
set_option autoImplicit false
open Set

/-- Long, nearly constant-speed intervals, available at every large speed. -/
def Slow (F : ℝ → ℝ) : Prop :=
  ∀ H : ℝ, 1 ≤ H → ∀ L : ℝ, 0 < L → ∀ N : ℝ, ∃ V : ℝ,
  ∀ v : ℝ, V ≤ v → ∃ x : ℝ, N ≤ x ∧ Flat F x (x + L*v) v H

/-- Entire tails of both samplings, with independent choices of the marks. -/
def Samples (A : Set ℕ) (B : ℕ) (F : ℝ → ℝ) (α β : ℝ) : Prop :=
  ∀ N : ℕ, ∃ u : ℝ,
  (∀ k : ℤ, u ≤ k → Hit A B N F k) ∧
  ∀ m : ℤ, u ≤ β + m*α → Hit A B N F (β + m*α)

variable {A : Set ℕ} {B : ℕ} {F : ℝ → ℝ} {α β : ℝ}

theorem first_time (ha : 0 < α) (β x : ℝ) :
    ∃ m : ℤ, x+1 ≤ β + m*α ∧ β + m*α ≤ x+1+α := by
  let y := (x+1-β)/α
  have l := (div_le_iff₀ ha).mp (Int.le_ceil y)
  have u := (lt_div_iff₀ ha).mp (show (⌈y⌉:ℝ)-1 < (x+1-β)/α by
    linarith [Int.ceil_lt_add_one y])
  exact ⟨⌈y⌉,by linarith,by linarith⟩

/-- No Diophantine quality beyond irrationality, no constraint on the phase. -/
theorem samples_fit (ha : 0 < α) (hi : Irrational α)
    (smooth : Slow F) (s : Samples A B F α β) : Fits A B := by
  intro H hH N
  obtain ⟨u,hx,hy⟩ := s N
  obtain ⟨V,hV⟩ := smooth H hH (32*(2*α+3)) (by positivity) u
  obtain ⟨r,hq,hr⟩ := large hi (32*(max H V))
  let v : ℝ := r.den / 32
  have hv : H ≤ v := by unfold v; linarith [le_max_left H V]
  have hv' : V ≤ v := by unfold v; linarith [le_max_right H V]
  obtain ⟨x,xu,f⟩ := hV v hv'
  obtain ⟨m,ml,mu⟩ := first_time ha β x
  let t : ℝ := β + m*α
  have band : Icc (t-1) (t + r.den*α + 1) ⊆ Icc x (x + 32*(2*α+3)*v) := by
    refine Icc_subset_Icc (by unfold t; linarith) ?_
    have q1 : (1:ℝ) ≤ r.den := by exact_mod_cast r.pos
    unfold t v
    nlinarith [mul_le_mul_of_nonneg_right q1 ha.le]
  refine ⟨F,t,α,v,r,ha,hv,by unfold v;linarith,hr,
    fun a a' b b' => f a (band a') b (band b'),?_,?_⟩
  · intro k hk
    exact hx k (xu.trans (band hk).1)
  · intro j _
    have id : t + j*α = β + ((m+j:ℤ):ℝ)*α := by
      unfold t
      push_cast
      ring
    rw [id]
    apply hy
    rw [← id]
    exact le_trans (show u ≤ t by unfold t; linarith) (le_add_of_nonneg_right (by positivity))

theorem samples_width (ha : 0 < α) (hi : Irrational α)
    (smooth : Slow F) (s : Samples A B F α β) : Wide A (2*B) :=
  fits_width (samples_fit ha hi smooth s)

end
end Erdos332.Curve

namespace Erdos332.Curve
noncomputable section
set_option autoImplicit false
open Set

/-- A mean value identity also including equal endpoints. -/
theorem midpoint {f g : ℝ → ℝ} {a b : ℝ}
    (hd : ∀ x : ℝ, 1 ≤ x → HasDerivAt f (g x) x) (a1 : 1 ≤ a) (ab : a ≤ b) :
    ∃ c ∈ Icc a b, f b - f a = g c * (b-a) := by
  rcases ab.eq_or_lt with he|hl
  · subst b
    exact ⟨a,⟨le_rfl,le_rfl⟩,by simp⟩
  have hc : ContinuousOn f (Icc a b) :=
    fun x hx => (hd x (a1.trans hx.1)).continuousAt.continuousWithinAt
  obtain ⟨c,cp,e⟩ := exists_hasDerivAt_eq_slope f g hl hc
    (fun x hx => hd x (a1.trans hx.1.le))
  exact ⟨c,⟨cp.1.le,cp.2.le⟩, ((eq_div_iff (by linarith : b-a ≠ 0)).mp e).symm⟩

theorem flat_of_band {f g : ℝ → ℝ} {x w H v : ℝ}
    (hd : ∀ t : ℝ, 1 ≤ t → HasDerivAt f (g t) t) (x1 : 1 ≤ x)
    (band : ∀ t ∈ Icc x w, H * |g t - v| ≤ v) : Flat f x w v H := by
  have ascent : ∀ b ∈ Icc x w, ∀ a ∈ Icc x w, a ≤ b →
      H * |f b - f a - v*(b-a)| ≤ v * |b-a| := by
    intro b hb a ha ab
    obtain ⟨c,hc,e⟩ := midpoint hd (x1.trans ha.1) ab
    have hc' := band c ⟨ha.1.trans hc.1,hc.2.trans hb.2⟩
    rw [e, ← sub_mul, abs_mul, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hc' (abs_nonneg _)
  intro a ha b hb
  rcases le_total b a with h|h
  · exact ascent a ha b hb h
  · rw [show f a - f b - v*(a-b) = -(f b - f a - v*(b-a)) by ring, abs_neg, abs_sub_comm a]
    exact ascent b hb a ha h

/-- No monotonicity of the derivative or of the curvature is assumed. -/
theorem slow_of_curvature {f g w : ℝ → ℝ}
    (hf : ∀ x : ℝ, 1 ≤ x → HasDerivAt f (g x) x)
    (hg : ∀ x : ℝ, 1 ≤ x → HasDerivAt g (w x) x)
    (fast : ∀ U V : ℝ, ∃ t : ℝ, U ≤ t ∧ V ≤ g t)
    (bend : ∀ e : ℝ, 0 < e → ∃ U : ℝ, ∀ x : ℝ, U ≤ x → |w x| ≤ e) :
    Slow f := by
  intro H hH L hL N
  have H0 : 0 < H := by linarith
  obtain ⟨U,hu⟩ := bend (1 / (H*L)) (by positivity)
  let a := max 1 (max N U)
  have a1 : 1 ≤ a := le_max_left _ _
  have an : N ≤ a := le_trans (le_max_left _ _) (le_max_right _ _)
  have au : U ≤ a := le_trans (le_max_right _ _) (le_max_right _ _)
  refine ⟨max 1 (g a),?_⟩
  intro v hv
  obtain ⟨v1,ga⟩ := max_le_iff.mp hv
  obtain ⟨b,ab,gb⟩ := fast a v
  have cg : ContinuousOn g (Icc a b) :=
    fun t ht => (hg t (a1.trans ht.1)).continuousAt.continuousWithinAt
  obtain ⟨x,hx,xv⟩ := intermediate_value_Icc ab cg (show v ∈ Icc (g a) (g b) from ⟨ga,gb⟩)
  have x1 := a1.trans hx.1
  refine ⟨x,an.trans hx.1,flat_of_band hf x1 ?_⟩
  intro t ht
  obtain ⟨c,hc,h⟩ := midpoint hg x1 ht.1
  have ce := hu c (au.trans (hx.1.trans hc.1))
  rw [← xv,h,abs_mul,abs_of_nonneg (sub_nonneg.mpr ht.1),xv]
  calc
    _ ≤ H * ((1 / (H*L)) * (L*v)) := by
      have tt : t-x ≤ L*v := by linarith [ht.2]
      exact mul_le_mul_of_nonneg_left (mul_le_mul ce tt (sub_nonneg.mpr ht.1)
        (by positivity)) H0.le
    _ = v := by field_simp

theorem power_bound {p : ℝ} (p0 : 0 < p) (V : ℝ) :
    ∃ U : ℝ, 1 ≤ U ∧ ∀ x : ℝ, U ≤ x → V ≤ x^p := by
  let W := max 1 V
  have hw : 0 ≤ W := le_trans zero_le_one (le_max_left _ _)
  refine ⟨max 1 (W^p⁻¹), le_max_left _ _, ?_⟩
  intro x hx
  have h := Real.rpow_le_rpow (Real.rpow_nonneg hw (p⁻¹))
    ((max_le_iff.mp hx).2) p0.le
  rw [Real.rpow_inv_rpow hw p0.ne'] at h
  exact le_trans (le_max_right _ _) h

theorem power_fast {c : ℝ} (c1 : 1 < c) (U V : ℝ) :
    ∃ t : ℝ, U ≤ t ∧ V ≤ c * t ^ (c-1) := by
  obtain ⟨X,x1,hX⟩ := power_bound (show 0 < c-1 by linarith) V
  let t := max X U
  have xt : X ≤ t := le_max_left _ _
  have t0 : 0 ≤ t := zero_le_one.trans (x1.trans xt)
  exact ⟨t,le_max_right _ _,le_trans (hX _ xt)
    (le_mul_of_one_le_left (Real.rpow_nonneg t0 _) c1.le)⟩

theorem power_bend {c : ℝ} (c1 : 1 < c) (c2 : c < 2) (e : ℝ) (he : 0 < e) :
    ∃ U : ℝ, ∀ x : ℝ, U ≤ x → |c * ((c-1)* x^(c-1-1))| ≤ e := by
  obtain ⟨U,u1,hu⟩ := power_bound (show 0 < 2-c by linarith) (c*(c-1)/e)
  refine ⟨U,?_⟩
  intro x hx
  have x0 : 0 < x := by linarith
  have a : 0 ≤ c := by linarith
  have b : 0 ≤ c-1 := by linarith
  rw [abs_of_nonneg (by positivity : 0 ≤ c * ((c-1)*x^(c-1-1))),
    show c-1-1 = -(2-c) by ring,Real.rpow_neg x0.le, ← mul_assoc, ← div_eq_mul_inv]
  exact (div_le_iff₀ (Real.rpow_pos_of_pos x0 _)).mpr (by
    linarith [(div_le_iff₀ he).mp (hu x hx)])

theorem power_slow {c : ℝ} (c1 : 1 < c) (c2 : c < 2) :
    Slow (fun x : ℝ => x^c) := by
  refine slow_of_curvature (g := fun x => c*x^(c-1))
    (w := fun x => c*((c-1)*x^(c-1-1))) ?_ ?_ (power_fast c1) (power_bend c1 c2)
  · intro x _
    exact Real.hasDerivAt_rpow_const (.inr c1.le)
  · intro x hx
    exact (Real.hasDerivAt_rpow_const
      (p := c-1) (Or.inl (show x ≠ 0 by linarith))).const_mul c

theorem power_width {A : Set ℕ} {B : ℕ} {c α β : ℝ}
    (c1 : 1 < c) (c2 : c < 2) (ha : 0 < α) (hi : Irrational α)
    (sam : Samples A B (fun x : ℝ => x^c) α β) : Wide A (2*B) :=
  samples_width ha hi (power_slow c1 c2) sam

end
end Erdos332.Curve

namespace Erdos332.Curve
noncomputable section
set_option autoImplicit false
open Set

/-- All sufficiently late marks must come from the specified samplings. -/
def Times (α β x : ℝ) : Prop := (∃ i : ℤ, x = i) ∨ ∃ j : ℤ, x = β + j*α

def Only (A : Set ℕ) (B : ℕ) (F : ℝ → ℝ) (α β : ℝ) : Prop :=
  ∀ u : ℝ, ∃ N : ℕ, ∀ a ∈ A, N ≤ a → ∃ t : ℝ,
    u ≤ t ∧ Times α β t ∧ F t ≤ a ∧ (a:ℝ) ≤ F t + B

def Steep (F : ℝ → ℝ) : Prop :=
  ∀ M : ℝ, ∃ u : ℝ, ∀ x y : ℝ, u ≤ x → x ≤ y → M*(y-x) ≤ F y - F x

theorem next_integer (u : ℝ) :
    ∃ e : ℝ, 0 < e ∧ ∀ k : ℤ, u < k → e ≤ (k:ℝ) - u := by
  refine ⟨(⌊u⌋:ℝ)+1-u,by linarith [Int.lt_floor_add_one u],?_⟩
  intro k hk
  have h : ⌊u⌋ < k := (Int.floor_lt).mpr hk
  have t : (⌊u⌋:ℝ)+1 ≤ k := by exact_mod_cast (show ⌊u⌋+1 ≤ k by omega)
  linarith

theorem lattice (r : ℚ) (β : ℝ) {x : ℝ} (h : Times r β x) :
    ∃ a : ℤ, x*r.den = a ∨ x*r.den = β*r.den+a := by
  rcases h with ⟨a,rfl⟩ | ⟨a,rfl⟩
  · exact ⟨a*r.den, .inl (by push_cast; rfl)⟩
  · have m : (r:ℝ)*r.den = r.num := by
      rw [Rat.cast_def,div_mul_cancel₀ _ (by positivity)]
    refine ⟨a*r.num, .inr ?_⟩
    push_cast
    rw [add_mul,mul_assoc,m]

theorem separated (r : ℚ) (β : ℝ) :
    ∃ e : ℝ, 0 < e ∧ ∀ x y : ℝ, Times r β x → Times r β y → x < y → e ≤ y-x := by
  obtain ⟨e0,p0,h0⟩ := next_integer 0
  obtain ⟨e1,p1,h1⟩ := next_integer (β*r.den)
  obtain ⟨e2,p2,h2⟩ := next_integer (-(β*r.den))
  let a := min e0 (min e1 e2)
  have va : 0 < a := lt_min p0 (lt_min p1 p2)
  have v0 : a ≤ e0 := min_le_left _ _
  have v1 : a ≤ e1 := (min_le_right _ _).trans (min_le_left _ _)
  have v2 : a ≤ e2 := (min_le_right _ _).trans (min_le_right _ _)
  have d0 : 0 < (r.den:ℝ) := by exact_mod_cast r.pos
  refine ⟨a/r.den,div_pos va d0,?_⟩
  intro x y tx ty xy
  have lt := mul_lt_mul_of_pos_right xy d0
  obtain ⟨i,hi⟩ := lattice r β tx
  obtain ⟨j,hj⟩ := lattice r β ty
  have unit : ((j-i:ℤ):ℝ) = (j:ℝ)-i := by push_cast; rfl
  rw [div_le_iff₀ d0, sub_mul]
  rcases hi with ei|ei <;> rcases hj with ej|ej
  · linarith [h0 (j-i) (by linarith)]
  · linarith [h2 (j-i) (by linarith)]
  · linarith [h1 (j-i) (by linarith)]
  · linarith [h0 (j-i) (by linarith)]

variable {A : Set ℕ} {B : ℕ} {F : ℝ → ℝ} {α β : ℝ}

theorem rational_obstruction (r : ℚ) (steep : Steep F)
    (h : Only A B F r β) {d : ℤ} (hd : d ∈ D_A A) : d ≤ (B:ℤ) := by
  by_contra! hbig
  obtain ⟨e,pe,sep⟩ := separated r β
  let M := ((d:ℝ)+B+1)/e
  have hd' : (B:ℝ) < d := by exact_mod_cast hbig
  have pM : 0 < M := div_pos (by linarith [Nat.cast_nonneg (α := ℝ) B]) pe
  obtain ⟨u,hu⟩ := steep M
  obtain ⟨N,hN⟩ := h u
  obtain ⟨a,b,ha,hb,na,nb,de⟩ := (mem_iff A d).mp hd N
  obtain ⟨y,yu,ty,yl,yr⟩ := hN a ha na
  obtain ⟨x,xu,tx,xl,xr⟩ := hN b hb nb
  have diff : (a:ℝ)-b = d := by exact_mod_cast de
  have xy : x < y := by
    by_contra! ans
    linarith [hu y x yu ans, mul_nonneg pM.le (sub_nonneg.mpr ans)]
  have scale : M*e = (d:ℝ)+B+1 := div_mul_cancel₀ _ pe.ne'
  linarith [hu x y xu xy.le,mul_le_mul_of_nonneg_left (sep x y tx ty xy) pM.le]

theorem exact_slope (hb : 0 < B) (ha : 0 < α) (slow : Slow F) (steep : Steep F)
    (s : Samples A B F α β) (h : Only A B F α β) :
    HasBoundedGaps (D_A A) ↔ Irrational α := by
  constructor
  · rintro ⟨W,_,hw⟩ ⟨r,rfl⟩
    obtain ⟨d,hd,l,_⟩ := hw ((B:ℤ)+1)
    have := rational_obstruction r steep h hd
    omega
  · intro hi
    exact ⟨2*B,by omega,samples_width ha hi slow s⟩

end
end Erdos332.Curve

namespace Erdos332.Curve
noncomputable section
set_option autoImplicit false
open Set

theorem steep_of_growing {f g : ℝ → ℝ}
    (hf : ∀ x : ℝ, 1 ≤ x → HasDerivAt f (g x) x)
    (hg : ∀ M : ℝ, ∃ U : ℝ, ∀ t : ℝ, U ≤ t → M ≤ g t) : Steep f := by
  intro M
  obtain ⟨U,hu⟩ := hg M
  refine ⟨max 1 U,?_⟩
  intro x y hx xy
  obtain ⟨x1,xu⟩ := max_le_iff.mp hx
  obtain ⟨c,hc,e⟩ := midpoint hf x1 xy
  rw [e]
  exact mul_le_mul_of_nonneg_right (hu c (xu.trans hc.1)) (sub_nonneg.mpr xy)

theorem power_steep {c : ℝ} (c1 : 1 < c) : Steep (fun x : ℝ => x^c) := by
  refine steep_of_growing (g := fun x => c*x^(c-1)) ?_ ?_
  · intro x _
    exact Real.hasDerivAt_rpow_const (.inr c1.le)
  · intro M
    obtain ⟨U,u1,hu⟩ := power_bound (show 0 < c-1 by linarith) M
    refine ⟨U,?_⟩
    intro x hx
    have x0 : 0 ≤ x := by linarith
    exact (hu x hx).trans (le_mul_of_one_le_left (Real.rpow_nonneg x0 _) c1.le)

theorem power_classification {A : Set ℕ} {B : ℕ} {c α β : ℝ}
    (hb : 0 < B) (c1 : 1 < c) (c2 : c < 2) (ha : 0 < α)
    (s : Samples A B (fun x : ℝ => x^c) α β)
    (h : Only A B (fun x : ℝ => x^c) α β) :
    HasBoundedGaps (D_A A) ↔ Irrational α :=
  exact_slope hb ha (power_slow c1 c2) (power_steep c1) s h

/-- Two phase-shifted power sequences. There are no unspecified parameters
or regularity hypotheses in the result for this family. -/
def Sequence (c α β : ℝ) : Set ℕ :=
  {a : ℕ | ∃ x : ℝ, 1 ≤ x ∧ Times α β x ∧ a = ⌈x^c⌉₊}

theorem rounded {c x : ℝ} (hx : 1 ≤ x) :
    x^c ≤ (⌈x^c⌉₊:ℝ) ∧ (⌈x^c⌉₊:ℝ) ≤ x^c + 1 := by
  have x0 : 0 ≤ x := by linarith
  exact ⟨Nat.le_ceil _,(Nat.ceil_lt_add_one (Real.rpow_nonneg x0 _)).le⟩

theorem standard_samples {c α β : ℝ} (c1 : 1 < c) :
    Samples (Sequence c α β) 1 (fun x : ℝ => x^c) α β := by
  intro N
  let a := max 1 (N:ℝ)
  have gen : ∀ x : ℝ, a ≤ x → Times α β x →
      Hit (Sequence c α β) 1 N (fun t : ℝ => t^c) x := by
    intro x hx tx
    obtain ⟨x1,xn⟩ := max_le_iff.mp hx
    obtain ⟨l,u⟩ := rounded (c := c) x1
    have xc : x ≤ x^c := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le x1 c1.le
    refine ⟨⌈x^c⌉₊,⟨x,x1,tx,rfl⟩, Nat.cast_le.mp (xn.trans (xc.trans l)), l, ?_⟩
    simpa only [Nat.cast_one] using u
  exact ⟨a,fun k hk => gen _ hk (.inl ⟨k,rfl⟩),
    fun j hj => gen _ hj (.inr ⟨j,rfl⟩)⟩

theorem standard_only {c α β : ℝ} (c1 : 1 < c) :
    Only (Sequence c α β) 1 (fun x : ℝ => x^c) α β := by
  intro u
  obtain ⟨N,n⟩ := exists_nat_gt (u^c+1)
  refine ⟨N,?_⟩
  rintro a ⟨x,x1,tx,rfl⟩ hN
  obtain ⟨l,h⟩ := rounded (c := c) x1
  have z : u ≤ x := by
    by_contra! p
    have le := Real.rpow_le_rpow (by linarith : 0 ≤ x) p.le (show 0 ≤ c by linarith)
    linarith [show (N:ℝ) ≤ ⌈x^c⌉₊ by exact_mod_cast hN]
  exact ⟨x,z,tx,l,by simpa only [Nat.cast_one] using h⟩

theorem shifted_powers {c α : ℝ} (β : ℝ)
    (c1 : 1 < c) (c2 : c < 2) (ha : 0 < α) :
    HasBoundedGaps (D_A (Sequence c α β)) ↔ Irrational α :=
  power_classification (B := 1) (by decide) c1 c2 ha
    (standard_samples c1) (standard_only c1)

theorem shifted_width_two {c α : ℝ} (β : ℝ)
    (c1 : 1 < c) (c2 : c < 2) (ha : 0 < α) (hi : Irrational α) :
    Wide (Sequence c α β) 2 :=
  power_width (B := 1) c1 c2 ha hi (standard_samples c1)

end
end Erdos332.Curve

namespace Erdos332.Curve
noncomputable section
set_option autoImplicit false
open Set

variable {A : Set ℕ} {B k : ℕ} {c α β : ℝ} {F : ℝ → ℝ}

def Scale (k : ℕ) (A : Set ℕ) : Set ℕ := (fun x => k*x) '' A

theorem slow_mul (s : Slow F) {d : ℝ} (hd : 0 < d) :
    Slow (fun x => d*F x) := by
  intro H hH L hL N
  obtain ⟨V,hV⟩ := s H hH (L*d) (by positivity) N
  refine ⟨V*d,?_⟩
  intro v hv
  obtain ⟨x,hx,g⟩ := hV (v/d) ((le_div_iff₀ hd).mpr hv)
  rw [show L*d*(v/d) = L*v by field_simp] at g
  refine ⟨x,hx,?_⟩
  intro a ha b hb
  have e : d*F a - d*F b - v*(a-b) = d*(F a - F b - v/d*(a-b)) := by
    field_simp
  rw [e,abs_mul,abs_of_pos hd,mul_left_comm H d]
  exact (mul_le_mul_of_nonneg_left (g a ha b hb) hd.le).trans (by
    rw [← mul_assoc, mul_div_cancel₀ _ hd.ne'])

theorem scale_samples (hk : 0 < k) (s : Samples A B F α β) :
    Samples (Scale k A) (k*B) (fun x => (k:ℝ)*F x) α β := by
  intro N
  obtain ⟨u,hx,hy⟩ := s N
  have g : ∀ t : ℝ, Hit A B N F t → Hit (Scale k A) (k*B) N (fun x => (k:ℝ)*F x) t := by
    rintro t ⟨a,ma,na,l,r⟩
    refine ⟨k*a,⟨a,ma,rfl⟩,na.trans (Nat.le_mul_of_pos_left _ hk),?_,?_⟩
    · push_cast
      exact mul_le_mul_of_nonneg_left l (by positivity)
    · push_cast
      rw [← mul_add]
      exact mul_le_mul_of_nonneg_left r (by positivity)
  exact ⟨u,fun x px => g _ (hx x px), fun y py => g _ (hy y py)⟩

theorem scaled_fit (hk : 0 < k) (c1 : 1 < c) (c2 : c < 2)
    (ha : 0 < α) (hi : Irrational α) (β : ℝ) :
    Fits (Scale k (Sequence c α β)) k := by
  have h := samples_fit ha hi
    (slow_mul (power_slow c1 c2) (Nat.cast_pos.mpr hk : 0 < (k:ℝ)))
    (scale_samples hk (standard_samples (α := α) (β := β) c1))
  simpa only [Nat.mul_one] using h

theorem scale_lower (A : Set ℕ) (hk : 0 < k) :
    ¬ Wide (Scale k A) (k-1) := by
  intro hw
  obtain ⟨d,hd,l,u⟩ := hw 1
  obtain ⟨_,_,⟨a,_,rfl⟩,⟨b,_,rfl⟩,_,_,e⟩ := (mem_iff _ _).mp hd 0
  push_cast at e
  have dk : d = (k:ℤ)*((a:ℤ)-b) := by rw [mul_sub]; exact e.symm
  have k0 : 0 < (k:ℤ) := by omega
  by_cases h : (a:ℤ) - b ≤ 0
  · have := mul_nonpos_of_nonneg_of_nonpos k0.le h
    omega
  have := le_mul_of_one_le_right k0.le (show 1 ≤ (a:ℤ)-b by omega)
  omega

theorem no_fixed_width (W : ℕ) :
    ∃ B > 0, ∃ A : Set ℕ, Fits A B ∧ ¬ Wide A W := by
  let c : ℝ := 3/2
  have hk : 0 < W+1 := Nat.succ_pos _
  refine ⟨W+1,hk,Scale (W+1) (Sequence c (Real.sqrt 2) 0),?_,?_⟩
  · exact scaled_fit hk (by norm_num [c]) (by norm_num [c]) (by positivity)
      irrational_sqrt_two 0
  · exact scale_lower _ hk

end
end Erdos332.Curve

namespace Erdos332.Curve
noncomputable section
set_option autoImplicit false
open Set

/-- The smooth criterion. Both derivative bounds concern just one curve. -/
def Smooth (f g w : ℝ → ℝ) : Prop :=
  (∀ x : ℝ, 1 ≤ x → HasDerivAt f (g x) x) ∧
  (∀ x : ℝ, 1 ≤ x → HasDerivAt g (w x) x) ∧
  (∀ M : ℝ, ∃ U : ℝ, ∀ t : ℝ, U ≤ t → M ≤ g t) ∧
  ∀ e : ℝ, 0 < e → ∃ U : ℝ, ∀ x : ℝ, U ≤ x → |w x| ≤ e

/-- Only one-sided membership is required on the two grids. -/
def Covers (A : Set ℕ) (B : ℕ) (F : ℝ → ℝ) (α β : ℝ) : Prop :=
  ∃ u : ℝ, ∀ t : ℝ, u ≤ t → Times α β t →
    ∃ a ∈ A, F t ≤ a ∧ (a:ℝ) ≤ F t + B

variable {A : Set ℕ} {B : ℕ} {f g w : ℝ → ℝ} {α β : ℝ}

theorem smooth_slow (h : Smooth f g w) : Slow f := by
  refine slow_of_curvature h.1 h.2.1 ?_ h.2.2.2
  intro U V
  obtain ⟨x,hx⟩ := h.2.2.1 V
  exact ⟨max U x, le_max_left _ _, hx _ (le_max_right _ _)⟩

theorem smooth_steep (h : Smooth f g w) : Steep f :=
  steep_of_growing h.1 h.2.2.1

theorem smooth_escapes (h : Steep f) (N : ℝ) :
    ∃ v : ℝ, ∀ y : ℝ, v ≤ y → N ≤ f y := by
  obtain ⟨x,hx⟩ := h 1
  refine ⟨max x (N + x - f x),?_⟩
  intro y hy
  obtain ⟨xy,yn⟩ := max_le_iff.mp hy
  linarith [hx x y le_rfl xy]

theorem covers_samples (h : Steep f) (s : Covers A B f α β) : Samples A B f α β := by
  intro N
  obtain ⟨u,hu⟩ := s
  obtain ⟨v,hv⟩ := smooth_escapes h N
  have obs : ∀ t : ℝ, max u v ≤ t → Times α β t → Hit A B N f t := by
    intro t ht tg
    obtain ⟨tu,tv⟩ := max_le_iff.mp ht
    obtain ⟨a,ma,l,r⟩ := hu t tu tg
    exact ⟨a,ma,Nat.cast_le.mp ((hv t tv).trans l),l,r⟩
  exact ⟨max u v,fun i hi => obs _ hi (.inl ⟨i,rfl⟩),fun j hj => obs _ hj (.inr ⟨j,rfl⟩)⟩

theorem curved_fit (h : Smooth f g w) (s : Covers A B f α β) (ha : 0 < α)
    (hi : Irrational α) : Fits A B :=
  samples_fit ha hi (smooth_slow h) (covers_samples (smooth_steep h) s)

theorem curved_width (h : Smooth f g w) (s : Covers A B f α β) (ha : 0 < α)
    (hi : Irrational α) : Wide A (2*B) :=
  fits_width (curved_fit h s ha hi)

theorem curved_iff (hb : 0 < B) (ha : 0 < α) (h : Smooth f g w)
    (s : Covers A B f α β) (r : Only A B f α β) :
    HasBoundedGaps (D_A A) ↔ Irrational α :=
  exact_slope hb ha (smooth_slow h) (smooth_steep h) (covers_samples (smooth_steep h) s) r

end
end Erdos332.Curve

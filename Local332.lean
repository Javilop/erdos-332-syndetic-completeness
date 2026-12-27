import Threshold332
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.Order.Ring.Abs

/-! A sequence of integer squares tracking an arithmetic progression within
a fixed error cannot continue for six times the fourth root of its step,
up to constant factors. All auxiliary estimates are integer inequalities. -/

namespace Erdos332.Rise.Separation

private lemma inc {x a n D : ℤ} (hx : 0<x) (hn : 0<n) (ha : 0≤a)
    (hm : n*D ≤ x^2) (hb : 1000000*D ≤ n^5) (haD : a*x ≤ D) :
    n*a ≤ x ∧ 1000*a ≤ n^2 := by
  have h : n*a ≤ x := by
    apply (mul_le_mul_iff_left₀ hx).mp
    nlinarith only [hm, mul_le_mul_of_nonneg_left haD hn.le]
  have h' : n*a^2 ≤ D := by nlinarith only [haD, mul_le_mul_of_nonneg_left h ha]
  refine ⟨h, ?_⟩
  have b : (1000*a)^2 ≤ (n^2)^2 := by
    apply (mul_le_mul_iff_left₀ hn).mp
    nlinarith only [h', hb]
  nlinarith only [b, sq_nonneg n, ha]

private lemma second {x y a b n E : ℤ} (hn : 1≤n) (hx : 0<x) (hy : x≤y)
    (he : 1000*E ≤ x) (ha : 0≤a) (hb : 0≤b) (h1 : n*a ≤ x) (h2 : n*b ≤ x)
    (h3 : 1000*a ≤ n^2) (h4 : 1000*b ≤ n^2)
    (hu : |2*y*(b-a)+a^2+b^2| ≤ 4*E) : 100*|b-a| ≤ n := by
  have i : 1000*a^2 ≤ x*n := by
    nlinarith only [mul_le_mul_of_nonneg_right h3 ha, mul_le_mul_of_nonneg_right h1 (by omega : 0≤n)]
  have j : 1000*b^2 ≤ x*n := by
    nlinarith only [mul_le_mul_of_nonneg_right h4 hb, mul_le_mul_of_nonneg_right h2 (by omega : 0≤n)]
  have k := mul_le_mul_of_nonneg_left hy (show 0≤n by omega)
  have l := mul_le_mul_of_nonneg_left hn hx.le
  apply (mul_le_mul_iff_left₀ (hx.trans_le hy)).mp
  obtain ⟨h₅,h₆⟩ := abs_le.mp hu
  rcases le_total a b with h|h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    nlinarith only [h₆,k,l,he,sq_nonneg a,sq_nonneg b,hx]
  · rw [abs_of_nonpos (sub_nonpos.mpr h)]
    nlinarith only [h₅,i,j,k,l,he,hx]

private lemma prod_small {x n b c : ℤ} (hb : 0 ≤ b) (h : n*b ≤ x) (hc : 100*|c| ≤ n) :
    100 * |b*c| ≤ x := by
  rw [abs_mul, abs_of_nonneg hb]
  nlinarith only [h, mul_le_mul_of_nonneg_right hc hb]

lemma third {x a b c n D E : ℤ} (hn : 1≤n) (hx : 0<x)
    (he : 1000*E ≤ x) (ha : 0≤a) (hb : 0≤b) (hc : 0≤c)
    (hm : n*D ≤ x^2) (hD : 1000000*D ≤ n^5)
    (haD : a*x ≤ D) (hbD : b*x ≤ D) (hcD : c*x ≤ D)
    (h1 : |2*(x+a)*(b-a)+a^2+b^2| ≤ 4*E)
    (h2 : |2*(x+a+b)*(c-b)+b^2+c^2| ≤ 4*E) : a - 2*b + c = 0 := by
  obtain ⟨ia,ja⟩ := inc hx hn ha hm hD haD
  obtain ⟨ib,jb⟩ := inc hx hn hb hm hD hbD
  obtain ⟨ic,jc⟩ := inc hx hn hc hm hD hcD
  have s := second hn hx (by omega : x ≤ x+a) he ha hb ia ib ja jb h1
  have t := second hn hx (by omega : x ≤ x+a+b) he hb hc ib ic jb jc h2
  have p := prod_small hb ib t
  have q := prod_small ha ia s
  have r := prod_small hc ic t
  have p' := prod_small hb ib s
  have h : |(x+a)*(a-2*b+c)| < x+a := by
    rw [abs_lt]
    obtain ⟨hs,ht⟩ := abs_le.mp h1
    obtain ⟨hu,hv⟩ := abs_le.mp h2
    have mulb {z : ℤ} (b : 100*|z| ≤ x) : -x ≤ 100*z ∧ 100*z ≤ x := by
      have := le_abs_self z
      have := neg_le_abs z
      omega
    obtain ⟨p1,p2⟩ := mulb p
    obtain ⟨q1,q2⟩ := mulb q
    obtain ⟨r1,r2⟩ := mulb r
    obtain ⟨z1,z2⟩ := mulb p'
    constructor <;> linarith
  rw [abs_mul, abs_of_pos (by omega : 0 < x+a)] at h
  have hh : |a-2*b+c| < 1 := by
    apply (mul_lt_mul_iff_right₀ (by omega : 0 < x+a)).mp
    simpa using h
  obtain ⟨hl,hu⟩ := abs_lt.mp hh
  omega

private lemma move {x y z D E : ℤ} (hxy : x ≤ y) (hyz : y ≤ z)
    (hD : 2*E ≤ D) (hs : z^2 - y^2 ≤ D + 2*E) : (z-y)*x ≤ D := by
  nlinarith only [hD,hs,mul_nonneg (sub_nonneg.mpr hyz)
    (show 0 ≤ z+y-2*x by omega)]

lemma local_third {x y z w n D E r : ℤ} (hn : 1≤n) (hx : 0<x)
    (he : 1000*E ≤ x) (hxy : x≤y) (hyz : y≤z) (hzw : z≤w)
    (hm : n*D ≤ x^2) (hD : 1000000*D ≤ n^5) (hd : 2*E ≤ D)
    (ex : |x^2-r| ≤ E) (ey : |y^2-(r+D)| ≤ E) (ez : |z^2-(r+2*D)| ≤ E)
    (ew : |w^2-(r+3*D)| ≤ E) :
    w - 3*z + 3*y - x = 0 := by
  obtain ⟨ex₁,ex₂⟩ := abs_le.mp ex
  obtain ⟨ey₁,ey₂⟩ := abs_le.mp ey
  obtain ⟨ez₁,ez₂⟩ := abs_le.mp ez
  obtain ⟨ew₁,ew₂⟩ := abs_le.mp ew
  have ha := move le_rfl hxy hd (by omega)
  have hb := move hxy hyz hd (by omega)
  have hc := move (hxy.trans hyz) hzw hd (by omega)
  have th := third hn hx he (sub_nonneg.mpr hxy) (sub_nonneg.mpr hyz)
    (sub_nonneg.mpr hzw) hm hD ha hb hc
    (by rw [abs_le]; constructor <;> nlinarith only [ex₁,ex₂,ey₁,ey₂,ez₁,ez₂])
    (by rw [abs_le]; constructor <;> nlinarith only [ey₁,ey₂,ez₁,ez₂,ew₁,ew₂])
  omega

end Erdos332.Rise.Separation

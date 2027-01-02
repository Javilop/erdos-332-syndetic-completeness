import ReturnGrid
import ReturnWindows

/-! No equidistribution hypothesis is left in the 46-hole result. -/
namespace Erdos332.Returns
open Set Shear
set_option autoImplicit false

theorem peel {v u : ℝ} (h : tor v = tor u) : ∃ k : ℤ, u-k=v := by
  have g : tor (u-v) = 0 := by
    change tor u - tor v = 0
    rw [h,sub_self]
  obtain ⟨k,e⟩ := (AddCircle.coe_eq_zero_iff 1).mp g
  rw [zsmul_eq_mul,mul_one] at e
  exact ⟨k,by linarith⟩

theorem visits {a : ℝ} (ha : Irrational a) : Visits a := by
  intro N
  let X := Ioo (992605/1000000:ℝ) (992625/1000000)
  let Y := Ioo (191836/1000000:ℝ) (191856/1000000)
  let O := (tor '' X) ×ˢ (tor '' Y)
  have f : IsOpenMap tor := QuotientAddGroup.isOpenMap_coe
  have op : IsOpen O := (f X isOpen_Ioo).prod (f Y isOpen_Ioo)
  obtain ⟨z,hz⟩ := Shear.mesh ha N 1000000
  obtain ⟨i,u,v,hv,eq⟩ := grid_hit z
  have here : (z+i • delta,base) ∈ O :=
    ⟨⟨v,hv,eq⟩,⟨191841/1000000,by unfold Y; constructor <;> norm_num,rfl⟩⟩
  obtain ⟨_,hit,n,l,rfl⟩ := mem_closure_iff.mp (hz i u) O op here
  obtain ⟨⟨x,⟨l₁,u₁⟩,e₁⟩,⟨b,⟨l₂,u₂⟩,e₂⟩⟩ := hit
  obtain ⟨p,hp⟩ := peel (u:=a*(n:ℝ)^2) e₁
  obtain ⟨q,hq⟩ := peel (u:=2*a*n) e₂
  refine ⟨n,l,p,q,?_,?_⟩
  · rw [hp]
    unfold Slab; push_cast; constructor <;> linarith
  · rw [hq]
    unfold Slab; push_cast; constructor <;> linarith

theorem no_edge {a : ℝ} (ha : Irrational a) : NoEdge a := by
  intro d k e
  by_cases z : d=0
  · subst d
    rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1/16)).mp e with w|w
    all_goals
      push_cast at w
      have u : (k:ℝ) < 0 := by linarith
      have v : (-1:ℝ) < k := by linarith
      have i : k < 0 := by exact_mod_cast u
      have j : -1 < k := by exact_mod_cast v
      omega
  have g := (irrational_iff_ne_rational a).mp ha
  have pos : (16:ℝ)*(d:ℝ)^2 ≠ 0 := by
    have d0 : (d:ℝ) ≠ 0 := by exact_mod_cast z
    positivity
  rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1/16)).mp e with w|w
  · apply g (16*k+9) (16*d^2) (by exact_mod_cast pos)
    push_cast; apply (eq_div_iff pos).mpr; linarith
  · apply g (16*k+7) (16*d^2) (by exact_mod_cast pos)
    push_cast; apply (eq_div_iff pos).mpr; linarith

theorem aperiodic {b : ℝ} (hb : Irrational b) : Aperiodic b := by
  intro d pos k e
  have h := (irrational_iff_ne_rational b).mp hb k d (by omega)
  apply h
  push_cast
  exact (eq_div_iff (by positivity)).mpr e

end Erdos332.Returns

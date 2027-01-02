import OvWide2
import OvWide3

/-! No common syndeticity width is implicit in either overlap test. -/
namespace Erdos332.Overlap.Cycle
open Finset
noncomputable section
set_option autoImplicit false

theorem energy (N i : ℕ) (hn : 0 < N) : en (N*130) (blend 130 N (up N) i) = 2 := by
  have he : ∀ t, dot 130 (up N t) (up N t) = 2 := price N
  simp only [en,blend_dot,he,sum_const,card_range,nsmul_eq_mul]
  have h : (N:ℝ) ≠ 0 := by positivity
  field_simp

theorem profile_eq (N i j : ℕ) (hn : 0 < N) (hij : i ≤ j) :
    dot (N*130) (blend 130 N (up N) i) (blend 130 N (up N) j) -
    dot (N*130) (blend 130 N (lo N) i) (blend 130 N (lo N) j) =
      (8/7:ℝ) * mass N (j-i) / N := by
  rw [blend_dot,blend_dot,← sub_div,← sum_sub_distrib]
  have e := slide N (j-i) hn i
  rw [show i+(j-i)=j by omega] at e
  simp only [match_dot,← mul_sum,← e,Nat.cast_sum]

def carries (A : Set ℕ) (N : ℕ) := ∀ d : ℕ, 0 < mass N d → (d:ℤ) ∈ D_A A

theorem fixed_multiple {A : Set ℕ} (N r : ℕ) (hn : 0 < N) (hr : 0 < r) (ha : carries A N) :
    fixed A (r*N) := by
  let f (d : ℕ) := r * mass N d
  have capf : ∀ i < r*N, f i ≤ r*N :=
    fun i _ => Nat.mul_le_mul_left r (mass_le N i)
  have supf : ∀ i, 0 < i → i < r*N → 0 < f i → (i:ℤ) ∈ D_A A := by
    intro i _ _ hp
    apply ha
    by_contra! e
    simp [f,Nat.eq_zero_of_le_zero e] at hp
  obtain ⟨F,hs,sz,hf⟩ := bounded_profile f _ capf supf
  refine ⟨F,8/(7*(r:ℝ)*N),N*130,blend 130 N (up N),blend 130 N (lo N),hs,
    ?_,by positivity,blend_rich (block N (N+r*N) hn) hn le_rfl,?_,?_⟩
  · have eq : r*N*(2*(r*N)) = 2*(r*N)^2 := by ring
    rw [eq] at sz
    omega
  · intro i j hij hj
    rw [profile_eq N i j hn hij]
    by_cases h : i = j
    · subst j
      rw [ite_eq_left rfl,Nat.sub_self,mass_diag]
      push_cast
      field_simp
    · rw [ite_eq_right h,hf _ (by omega) (by omega)]
      unfold f
      push_cast
      field_simp
  · simp [energy N _ hn]

theorem all_grid {A : Set ℕ} (N : ℕ) (hn : 0 < N) (ha : carries A N) : grid A := by
  intro n
  exact ⟨(n+1)*N,by have := Nat.mul_le_mul_left (n+1) hn;omega,
    fixed_multiple N (n+1) hn (by omega) ha⟩

theorem all_trace {A : Set ℕ} (N : ℕ) (hn : 0 < N) (ha : carries A N) : test A 2 := by
  apply test_of_passes
  intro H _
  obtain ⟨F,hs,hf⟩ := realize (H:=H) (mass N) (fun d _ _ hp => ha d hp)
  refine ⟨N*130,blend 130 N (up N),blend 130 N (lo N),⟨blend_rich (block N (N+H) hn)
    hn le_rfl,F,hs,8/(7*(N:ℝ)),8/7,by positivity,by norm_num,?_⟩,fun i _ => (energy N i hn).le⟩
  intro i j hij hj
  rw [profile_eq N i j hn hij]
  by_cases h : i=j
  · subst j
    rw [ite_eq_left rfl,Nat.sub_self,mass_diag]
    field_simp
  · rw [ite_eq_right h,hf _ (by omega) (by omega)]
    field_simp

theorem unbounded (w : ℕ) :
    ∃ (A : Set ℕ) (z : ℤ), test A 2 ∧ grid A ∧ HasBoundedGaps (D_A A) ∧
      ∀ d ∈ D_A A, z ≤ d → z+(w:ℤ) ≤ d := by
  let N := w+1
  have hn : 0 < N := by unfold N;omega
  have ha : carries (stripes N) N := fun d => occurs N d hn
  refine ⟨stripes N,↑(64*N),all_trace N hn ha,all_grid N hn ha,grid_valid (all_grid N hn ha),?_⟩
  intro d hd hl
  by_contra! h
  exact gap N hn d hl (by unfold N at *;omega) hd

end
end Erdos332.Overlap.Cycle

import ReturnUpper
import ReturnLower

/-! Transport of the two integer certificates to the actual quadratic
orbit, with no exception at a turn of the circle. -/
namespace Erdos332.Returns
open Set Interlock Filter
set_option autoImplicit false

theorem avoid_midpoint {y : ℝ} (n : ¬ Near y (1/2) (1/16)) :
    |y - (⌊y+1/2⌋:ℝ)| ≤ 7/16 := by
  let k := ⌊y+1/2⌋
  have a : (k:ℝ) ≤ y+1/2 := Int.floor_le _
  have b : y+1/2 < (k:ℝ)+1 := Int.lt_floor_add_one _
  change |y - (k:ℝ)| ≤ 7/16
  rw [abs_le]
  constructor
  · by_contra! h
    apply n
    refine ⟨k-1,?_⟩
    push_cast; rw [abs_lt]; constructor <;> linarith
  · by_contra! h
    apply n
    exact ⟨k,abs_lt.mpr ⟨by linarith, by linarith⟩⟩

theorem enters {a b : ℝ} (ha : Band a) (hb : Slab b 0 500000) (x : ℝ) :
    ∃ i : ℤ, -23 ≤ i ∧ i ≤ 23 ∧ Near (angleAt a b x i) (1/2) (1/16) := by
  by_contra! e
  apply upper_checked a b x (fun i => ⌊angleAt a b x i + 1/2⌋) ha hb
  intro i lo hi
  exact avoid_midpoint (e i lo hi)

theorem signed_slope {a : ℝ} (ha : Band a) (b x : ℝ) :
    ∃ i : ℤ, -23 ≤ i ∧ i ≤ 23 ∧ Near (angleAt a b x i) (1/2) (1/16) := by
  let k := ⌊b+1/2⌋
  have l : (k:ℝ) ≤ b+1/2 := Int.floor_le _
  have u : b+1/2 < (k:ℝ)+1 := Int.lt_floor_add_one _
  rcases le_total (k:ℝ) b with p|p
  · have hb : Slab (b-k) 0 500000 := by
      unfold Slab; push_cast; constructor <;> linarith
    obtain ⟨i,r,s,m,h⟩ := enters ha hb x
    refine ⟨i,r,s,m+k*i,?_⟩
    rw [show angleAt a b x i-((m+k*i:ℤ):ℝ)-1/2 =
      angleAt a (b-k) x i-m-1/2 by unfold angleAt; push_cast; ring]
    exact h
  · have hb : Slab (k-b) 0 500000 := by
      unfold Slab; push_cast; constructor <;> linarith
    obtain ⟨i,r,s,m,h⟩ := enters ha hb x
    refine ⟨-i,by omega,by omega,m-k*i,?_⟩
    rw [show angleAt a b x (-i)-((m-k*i:ℤ):ℝ)-1/2 =
      angleAt a (k-b) x i-m-1/2 by unfold angleAt; push_cast; ring]
    exact h

theorem forty_seven {a : ℝ} (ha : Band a) (z : ℤ) :
    ∃ d ∈ Arc a, z ≤ d ∧ d < z+47 := by
  let n := z + 23
  obtain ⟨i,l,u,w⟩ := signed_slope ha (2*a*n) (a*(n:ℝ)^2)
  refine ⟨n+i,?_,by dsimp [n]; omega,by dsimp [n]; omega⟩
  change Near (a*((n+i:ℤ):ℝ)^2) _ _
  rw [show a*((n+i:ℤ):ℝ)^2 = angleAt a (2*a*n) (a*(n:ℝ)^2) i by
    unfold angleAt; push_cast; ring]
  exact w

/-- Only one box in the two-dimensional equidistribution theorem is needed. -/
def Visits (a : ℝ) : Prop :=
  ∀ N : ℕ, ∃ n ≥ N, ∃ p q : ℤ,
    Slab (a*(n:ℝ)^2-p) 992605 992625 ∧ Slab (2*a*n-q) 191836 191856

theorem forty_six {a : ℝ} (ha : Band a) (hits : Visits a) (N : ℕ) :
    ∃ n ≥ N, ∀ d ∈ Arc a, d < (n:ℤ)-23 ∨ (n:ℤ)+22 < d := by
  obtain ⟨n,l,p,q,x,b⟩ := hits N
  refine ⟨n,l,?_⟩
  rintro d ⟨m,h⟩
  by_contra! e
  obtain ⟨k,r⟩ := lower_box ha b x (d-n) (by omega) (by omega)
  let t := k+p+q*(d-n)
  have f : angleAt a (2*a*n-q) (a*(n:ℝ)^2-p) (d-n) - k =
      a*(d:ℝ)^2-t := by dsimp [angleAt,t]; push_cast; ring
  rw [f,abs_lt] at r
  rw [abs_lt] at h
  have u : (t:ℝ) < m+1 := by linarith
  have v : (m:ℝ) < t := by linarith
  have u' : t < m+1 := by exact_mod_cast u
  have v' : m < t := by exact_mod_cast v
  omega

theorem delay_cutoff {a : ℝ} (ha : Band a) (hits : Visits a) (h : ℕ) :
    Delay (Arc a) h ↔ 24 ≤ h := by
  constructor
  · intro delay
    obtain ⟨N,g⟩ := eventually_atTop.mp delay
    obtain ⟨n,l,f⟩ := forty_six ha hits (N+1)
    obtain ⟨d,v,u,w⟩ := g (n-1) (by omega)
    have := f d v
    omega
  · intro p
    apply Eventually.of_forall
    intro r
    obtain ⟨d,v,u,w⟩ := forty_seven ha ((r:ℤ)+1-h)
    exact ⟨d,v,by omega,by omega⟩

end Erdos332.Returns

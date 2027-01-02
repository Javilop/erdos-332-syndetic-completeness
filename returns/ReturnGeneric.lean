import ReturnJoint
import Mathlib.Topology.Instances.Irrational

/-! A residual set of parameter pairs. This argument imposes no
lower bound on the radii, even at extremely sparse observation times. -/
namespace Erdos332.Returns
open Set Interlock Filter Topology
set_option autoImplicit false

theorem near_open {f : ℝ × ℝ → ℝ} (k : Continuous f) (s : ℝ) :
    IsOpen {p | Near (f p) 0 s} := by
  have eq : {p | Near (f p) 0 s} = ⋃ n : ℤ, {p | |f p - n - 0| < s} := by
    ext x; simp [Near]
  rw [eq]
  exact isOpen_iUnion fun _ => isOpen_lt ((k.sub continuous_const).sub continuous_const).abs
    continuous_const

theorem grid (x ε : ℝ) (n : ℕ) (large : 1 < ε*n) (pos : 0 < ε) :
    ∃ (y : ℝ) (m : ℤ), dist y x < ε ∧ y*n = m := by
  have h : (0:ℝ) < n := by
    by_contra! h
    linarith [mul_nonpos_of_nonneg_of_nonpos pos.le h]
  let m := ⌊x * n⌋
  refine ⟨m / (n:ℝ),m,?_,div_mul_cancel₀ _ h.ne'⟩
  rw [Real.dist_eq,abs_lt]
  have low : (m:ℝ)/(n:ℝ) < x + ε := by
    rw [div_lt_iff₀ h]; dsimp [m]; linarith [Int.floor_le (x*(n:ℝ))]
  have high : x - ε < (m:ℝ)/(n:ℝ) := by
    rw [lt_div_iff₀ h]; dsimp [m]; linarith [Int.lt_floor_add_one (x*(n:ℝ))]
  constructor <;> linarith

variable {q : ℕ → ℕ} {ρ : ℕ → ℝ}

def Stage (q : ℕ → ℕ) (ρ : ℕ → ℝ) (i : ℤ × ℕ) : Set (ℝ × ℝ) :=
  {p | ∃ j ≥ i.2+i.1.natAbs, Primary q ρ p.1 j ∧ Near (p.2 * (((q j:ℤ)+i.1).toNat:ℝ)) 0 (ρ j)}

theorem stage_open (i : ℤ × ℕ) : IsOpen (Stage q ρ i) := by
  have eq : Stage q ρ i =
      ⋃ j ≥ i.2+i.1.natAbs, ({p : ℝ × ℝ | Near (p.1 * q j) 0 (ρ j)} ∩
        {p | Near (p.1 * (q j : ℝ)^2) 0 (ρ j)}) ∩
        {p | Near (p.2 * (((q j:ℤ)+i.1).toNat:ℝ)) 0 (ρ j)} := by
    ext x; simp [Stage,Primary,and_left_comm,and_comm]
  rw [eq]
  exact isOpen_iUnion fun _ => isOpen_iUnion fun _ =>
    ((near_open (continuous_fst.mul continuous_const) _).inter
      (near_open (continuous_fst.mul continuous_const) _)).inter
        (near_open (continuous_snd.mul continuous_const) _)

theorem exact_near {x : ℝ} {a : ℤ} {s : ℝ} (e : x = a) (l : 0 < s) : Near x 0 s :=
  ⟨a,by simpa [e] using l⟩

theorem stage_dense (c : Clock q) (e : Radii ρ) (i : ℤ × ℕ) : Dense (Stage q ρ i) := by
  rw [Metric.dense_iff]
  intro p ε pos
  obtain ⟨m,hm⟩ := exists_nat_gt (1/ε)
  let j := m+i.2+i.1.natAbs
  have base : j ≤ q j := c.1.id_le j
  have big (a : ℕ) (l : m ≤ a) : 1 < ε*(a:ℝ) := by
    have d : (m:ℝ) ≤ a := by exact_mod_cast l
    have z := (div_lt_iff₀ pos).mp (hm.trans_le d)
    rwa [mul_comm]
  have val : j = m+i.2+i.1.natAbs := rfl
  obtain ⟨x,k,hx,xk⟩ := grid p.1 ε (q j) (big _ (by omega)) pos
  obtain ⟨y,l,hy,yl⟩ := grid p.2 ε ((q j:ℤ)+i.1).toNat (big _ (by omega)) pos
  refine ⟨(x,y),Metric.mem_ball.mpr ?_,j,by omega,⟨exact_near xk (e.1 _),?_⟩,
    exact_near yl (e.1 _)⟩
  · rw [Prod.dist_eq]; exact max_lt hx hy
  · apply exact_near (a:=k*q j) _ (e.1 _)
    change x * (q j:ℝ)^2 = _
    push_cast; rw [sq,← mul_assoc,xk]

def Typical (q : ℕ → ℕ) (ρ : ℕ → ℝ) : Set (ℝ × ℝ) :=
  (⋂ i, Stage q ρ i) ∩ ({x : ℝ | Irrational x} ×ˢ {x : ℝ | Irrational x})

theorem typical (c : Clock q) (e : Radii ρ) :
    Dense (Typical q ρ) ∧ IsGδ (Typical q ρ) := by
  have a : IsGδ (⋂ i, Stage q ρ i) := IsGδ.iInter_of_isOpen stage_open
  have b : IsGδ ({x : ℝ | Irrational x} ×ˢ {x : ℝ | Irrational x}) :=
    (IsGδ.setOfPred_irrational.preimage continuous_fst).inter
      (IsGδ.setOfPred_irrational.preimage continuous_snd)
  exact ⟨Dense.inter_of_Gδ a b (dense_iInter_of_isOpen stage_open (stage_dense c e))
    (dense_irrational.prod dense_irrational), a.inter b⟩

theorem frequent {p : ℝ × ℝ} (c : Clock q) (h : p ∈ Typical q ρ) :
    Joint q ρ p.1 p.2 := by
  intro d N
  obtain ⟨j,l,g,w⟩ := mem_iInter.mp h.1 (d,N)
  change N+d.natAbs ≤ j at l
  have : j ≤ q j := c.1.id_le j
  exact ⟨j,by omega,g,((q j:ℤ)+d).toNat,by omega,w⟩

end Erdos332.Returns

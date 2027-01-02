import Mathlib.Topology.Instances.AddCircle.DenseSubgroup
import Mathlib.Topology.Algebra.Group.SubmonoidClosure
import Mathlib.Topology.Instances.AddCircle.Real
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

/-! A direct proof by taking the two limits in opposite orders.
Only density for the linear irrational rotation is imported. -/
namespace Erdos332.Returns.Shear
open Set Topology
set_option autoImplicit false
noncomputable section

abbrev T := AddCircle (1:ℝ)
def tor (x : ℝ) : T := x
def pos (a : ℝ) (n : ℕ) := tor (a*(n:ℝ)^2)
def slope (a : ℝ) (n : ℕ) := tor (2*a*n)
def points (a : ℝ) (P : ℕ → Prop) : Set (T × T) :=
  {z | ∃ n : ℕ, P n ∧ z = (pos a n, slope a n)}
def fiber (a : ℝ) (P : ℕ → Prop) (x b : T) : Prop :=
  (x,b) ∈ closure (points a P)

variable {a : ℝ} {x y b c δ : T} {P Q R : ℕ → Prop}

theorem shift_pos (a : ℝ) (n m : ℕ) :
    pos a (n+m) = pos a n + pos a m + m • slope a n := by
  change tor _ = tor (a*(n:ℝ)^2 + a*(m:ℝ)^2 + m • (2*a*n))
  congr 1; simp only [nsmul_eq_mul,Nat.cast_add]; ring

theorem shift_slope (a : ℝ) (n m : ℕ) :
    slope a (n+m) = slope a n + slope a m := by
  change tor _ = tor (2*a*n + 2*a*m)
  congr 1; push_cast; ring

theorem add (h : fiber a P x b) (g : fiber a Q y c)
    (sum : ∀ n m, P n → Q m → R (n+m))
    (cross : ∀ m, Q m → m • b = δ) :
    fiber a R (x+y+δ) (b+c) := by
  let f : T × T → T × T := fun z => (x+z.1+δ,b+z.2)
  have fcont : Continuous f :=
    ((continuous_const.add continuous_fst).add continuous_const).prodMk
      (continuous_const.add continuous_snd)
  change (y,c) ∈ closure (points a Q) at g
  suffices hh : points a Q ⊆ f ⁻¹' closure (points a R) from
    closure_minimal hh (isClosed_closure.preimage fcont) g
  rintro _ ⟨m,hm,rfl⟩
  let s : T × T → T × T := fun z => (z.1+pos a m+m • z.2,z.2+slope a m)
  have scont : Continuous s :=
    ((continuous_fst.add continuous_const).add
      ((continuous_nsmul m).comp continuous_snd)).prodMk
        (continuous_snd.add continuous_const)
  have eq : f (pos a m,slope a m) = s (x,b) := by
    dsimp [f,s]; rw [cross m hm]
  rw [mem_preimage,eq]
  suffices hh : points a P ⊆ s ⁻¹' closure (points a R) from
    closure_minimal hh (isClosed_closure.preimage scont) h
  rintro _ ⟨n,hn,rfl⟩
  exact subset_closure (s:=points a R)
    ⟨n+m,sum n m hn hm,by dsimp [s]; rw [shift_pos,shift_slope]⟩

theorem lift (ha : Irrational a) (b : T) (r m : ℕ) (hm : 0 < m)
    (inc : ∀ n : ℕ, P (r + m*n)) : ∃ x, fiber a P x b := by
  let step := tor ((↑(2*m:ℕ):ℝ)*a)
  have hd : DenseRange (fun n : ℕ => n • step) := by
    rw [← denseRange_zsmul_iff_nsmul]
    exact AddCircle.denseRange_zsmul_coe_iff.mpr (by
      rw [div_one]
      exact ha.natCast_mul (by omega))
  let C := Prod.snd '' closure (points a P)
  have hc : IsClosed C := isClosedMap_snd_of_compactSpace _ isClosed_closure
  let f := fun t : T => slope a r + t
  have maps : range (fun n : ℕ => n • step) ⊆ f ⁻¹' C := by
    rintro _ ⟨n,rfl⟩
    refine ⟨(pos a (r+m*n),slope a (r+m*n)),subset_closure ⟨r+m*n,inc n,rfl⟩,?_⟩
    change slope a (r+m*n) = slope a r + n • step
    rw [shift_slope]
    congr 1
    change tor _ = tor (n • ((↑(2*m:ℕ):ℝ)*a))
    congr 1; rw [nsmul_eq_mul]; push_cast; ring
  have cont : Continuous f := by
    have h1 : Continuous (fun _ : T => slope a r) := continuous_const
    have h2 : Continuous (fun t : T => t) := continuous_id
    exact h1.add h2
  have hit : f (b-slope a r) ∈ C := closure_minimal maps (hc.preimage cont) (hd _)
  dsimp [f] at hit
  rw [add_sub_cancel] at hit
  obtain ⟨⟨x,y⟩,hx,he⟩ := hit
  change y=b at he
  subst y
  exact ⟨x,hx⟩

end
end Erdos332.Returns.Shear

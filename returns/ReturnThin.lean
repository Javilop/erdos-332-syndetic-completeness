import ReturnTransfer

/-! Local sparsity follows from aperiodicity of the ordinary rotation
and the gaps of the observation clock, without any mixing assumption. -/
namespace Erdos332.Returns
open Set Interlock Filter Topology
set_option autoImplicit false

def Aperiodic (β : ℝ) : Prop := ∀ d : ℕ, 0 < d → ∀ m : ℤ, β*d ≠ m
def Far (S : Set ℕ) : Prop :=
  ∀ L : ℕ, ∃ N : ℕ, ∀ x ∈ S, ∀ y ∈ S, N ≤ x → x < y → x+L < y

theorem away {x : ℝ} (p : ∀ m : ℤ, x ≠ m) :
    ∃ r : ℝ, 0 < r ∧ ∀ m : ℤ, r ≤ |x-m| := by
  let k := ⌊x⌋
  have a : (k:ℝ) < x := lt_of_le_of_ne (Int.floor_le _) (Ne.symm (p k))
  have b : x < (k:ℝ)+1 := Int.lt_floor_add_one _
  refine ⟨min (x-k) (k+1-x),lt_min (by linarith) (by linarith),?_⟩
  intro m
  rcases le_or_gt m k with l|l
  · have g : (m:ℝ) ≤ k := by exact_mod_cast l
    exact (min_le_left _ _).trans ((sub_le_sub_left g x).trans (le_abs_self _))
  · have g : (k:ℝ)+1 ≤ m := by exact_mod_cast (show k+1 ≤ m by omega)
    exact (min_le_right _ _).trans (by linarith [neg_le_abs (x-m)])

variable {q : ℕ → ℕ} {ρ : ℕ → ℝ} {α β : ℝ}

theorem apart (e : Radii ρ) (ap : Aperiodic β) {d : ℕ} (pos : 0 < d) :
    ∀ᶠ j in atTop, ∀ x : ℕ, q j ≤ x →
      Regular q ρ α β x → ¬Regular q ρ α β (x+d) := by
  obtain ⟨r,l,h⟩ := away (ap d pos)
  have w : ∀ᶠ j in atTop, ρ j < r/2 :=
    e.2.2.eventually (gt_mem_nhds (half_pos l))
  refine w.mono ?_
  intro j j0 x g a b
  obtain ⟨k,s⟩ := a.2.1 j g
  obtain ⟨m,t⟩ := b.2.1 j (by omega)
  have f := not_lt.mpr (h (m-k))
  rw [abs_lt] at s t
  apply f
  rw [abs_lt]
  push_cast at t ⊢
  constructor <;> linarith

theorem regular_far (e : Radii ρ) (ap : Aperiodic β) :
    Far {n | Regular q ρ α β n} := by
  intro L
  have all : ∀ᶠ j in atTop, ∀ d ∈ Icc 1 L, ∀ x : ℕ, q j ≤ x →
      Regular q ρ α β x → ¬Regular q ρ α β (x+d) :=
    (eventually_all_finite (finite_Icc _ _)).mpr fun _ hd => apart e ap hd.1
  obtain ⟨j,h⟩ := all.exists
  refine ⟨q j,?_⟩
  intro x a y b le lt
  by_contra! h'
  have k := h (y-x) ⟨by omega,by omega⟩ x le a
  rw [show x+(y-x)=y by omega] at k
  exact k b

theorem clock_far (c : Clock q) : Far (range q) := by
  intro L
  obtain ⟨j,m⟩ := eventually_atTop.mp (c.2 L)
  refine ⟨q j,?_⟩
  rintro _ ⟨i,rfl⟩ _ ⟨k,rfl⟩ e f
  have t := c.1.le_iff_le.mp e
  have u := c.1.lt_iff_lt.mp f
  exact (m i t).trans_le (c.1.monotone (show i+1 ≤ k by omega))

theorem Far.local {S : Set ℕ} (s : Far S) (L : ℕ) :
    ∃ N, ∀ x ≥ N, ∀ a ∈ S, ∀ b ∈ S, x ≤ a → a ≤ x+L →
      x ≤ b → b ≤ x+L → a=b := by
  obtain ⟨N,g⟩ := s L
  refine ⟨N,?_⟩
  intro x w a u b v lo hi lo' hi'
  rcases lt_trichotomy a b with l|l|l
  · have := g a u b v (by omega) l
    omega
  · exact l
  · have := g b v a u (by omega) l
    omega

end Erdos332.Returns

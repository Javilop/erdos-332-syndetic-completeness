import ReturnCycle

/-! A fixed open box of phases and slopes omits the closed target
for 46 observations, uniformly on the same parameter interval. -/
namespace Erdos332.Returns
set_option autoImplicit false

def missCell (i k : ℤ) : Bool :=
  decide (499 * 992625 + dom 191836 191856 i (i^2) - 499000000*k < 218312500 ∧
    -(499 * 992605) + dom 191836 191856 (-i) (-(i^2)) + 499000000*k < 218312500)

def misses : ℤ → List ℤ → Bool
  | i,[] => decide (i = 23)
  | i,k::ks => missCell i k && misses (i+1) ks

theorem miss_check {j : ℤ} {ks : List ℤ} (e : misses j ks = true)
    (i : ℤ) (lo : j ≤ i) (hi : i < 23) : ∃ k : ℤ, missCell i k = true := by
  induction ks generalizing j with
  | nil => simp [misses] at e; omega
  | cons k ks ih =>
    rw [misses,Bool.and_eq_true] at e
    by_cases h : j=i
    · exact ⟨k,h ▸ e.1⟩
    exact ih e.2 (by omega)

theorem lower_checked (i : ℤ) (lo : -23 ≤ i) (hi : i ≤ 22) :
    ∃ k : ℤ, missCell i k = true :=
  miss_check (j:= -23) (ks:=[-2,-2,-2,-2,-2,-2,-2,-2,-1,-1,-1,-1,-1,-1,-1,
    0,0,0,0,0,0,1,1,1,1,1,2,2,2,2,2,3,3,3,3,4,4,4,4,5,5,5,5,6,6,6])
    (by decide +kernel) i lo (by omega)

theorem lower_box {a b x : ℝ} (ha : Band a) (hb : Slab b 191836 191856)
    (hx : Slab x 992605 992625) (i : ℤ) (lo : -23 ≤ i) (hi : i ≤ 22) :
    ∃ k : ℤ, |angleAt a b x i - k| < 7/16 := by
  obtain ⟨k,e⟩ := lower_checked i lo hi
  obtain ⟨p,q⟩ := of_decide_eq_true e
  have v := dom_bound ha hb i (i^2)
  have w := dom_bound ha hb (-i) (-(i^2))
  have a1 : (499:ℝ) * 992625 + dom 191836 191856 i (i^2) - 499000000*(k:ℝ) <
      218312500 := by exact_mod_cast p
  have a2 : -((499:ℝ) * 992605) + dom 191836 191856 (-i) (-(i^2)) +
      499000000*(k:ℝ) < 218312500 := by exact_mod_cast q
  obtain ⟨l,u⟩ := hx
  push_cast at v w l u
  refine ⟨k,abs_lt.mpr ?_⟩
  unfold angleAt
  constructor <;> linarith only [v,w,l,u,a1,a2]

end Erdos332.Returns

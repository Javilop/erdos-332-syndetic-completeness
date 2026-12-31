import SignalEnergies

/-! The predicate on A uses only sums of squares of sliding counts.
Every scale is determined by the cardinality of the sample. -/
namespace Erdos332.Signal

set_option autoImplicit false

def good (M j : ℕ) (xs : List ℕ) : Prop :=
  let L := xs.length
  let Z := rise xs
  let C := census xs L
  Z ≤ 2*L ∧ 2*(L*Z) = j*L + 2*C ∧
    4*(2*area xs + L^2*Z) ≤ (j^2+M^2)*L + 4*((2*L+1)*C)

def quadratic (A : Set ℕ) (M : ℕ) : Prop :=
  ∀ j N : ℕ, ∃ xs : List ℕ, xs.Pairwise (· < ·) ∧ (∀ x ∈ xs, x ∈ A) ∧
    N < xs.length ∧ good M j xs

theorem good_iff {xs : List ℕ} (hs : xs.Pairwise (· < ·)) (M j : ℕ) :
    good M j xs ↔ passes M j xs := by
  obtain ⟨h1,h2⟩ := first_two hs
  have h3 := third hs
  simp only [good,passes]
  rw [← h2,h3]
  omega

theorem quadratic_iff (A : Set ℕ) (M : ℕ) : quadratic A M ↔ width A M := by
  rw [← exact_at]
  constructor
  · intro h j N
    obtain ⟨xs,hs,hm,hl,hh⟩ := h j N
    exact ⟨xs,hs,hm,hl,(good_iff hs M j).mp hh⟩
  · intro h j N
    obtain ⟨xs,hs,hm,hl,hh⟩ := h j N
    exact ⟨xs,hs,hm,hl,(good_iff hs M j).mpr hh⟩

/-- A finite-sample consequence with no asymptotic loss. -/
theorem proportion {b M : ℕ} {xs : List ℕ} (hs : xs.Pairwise (· < ·))
    (h : good M (2*b+M+1) xs) :
    (2*M+1)*xs.length ≤ 2*(M+1)^2 * near b M (scan xs.length xs) :=
  many_pairs rfl ((good_iff hs M _).mp h)

end Erdos332.Signal

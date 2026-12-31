import SignalValue

/-! A concrete threshold for the family with a hidden positive-difference set.
Only energies at integer heights and the three forbidden small lengths enter.
The construction of computable examples and coding argument are in the text. -/
namespace Erdos332.Signal

set_option autoImplicit false

def certificate (A : Set ℕ) (j N : ℕ) (xs : List ℕ) : Prop :=
  let L := xs.length
  xs.Pairwise (· < ·) ∧ (∀ x ∈ xs, x ∈ A) ∧ L = 24*(N+1) ∧
  rise xs ≤ 2*L ∧ X xs = j*L ∧ 3*Y xs ≤ (3*j^2+14)*L

def blind (A : Set ℕ) := ∀ N : ℕ, ∀ j ≤ N, ∃ xs : List ℕ, certificate A j N xs

theorem blind_reaches {A : Set ℕ} (h : blind A) : reaches A 59 3 := by
  intro N
  have hc : ∀ j : ℕ, ∃ xs : List ℕ, certificate A (min j N) N xs :=
    fun j => h N (min j N) (min_le_right j N)
  choose f hf using hc
  have ht (i : ℕ) (hi : i ≤ N) : certificate A i N (f i) := by
    have := hf i
    rwa [min_eq_left hi] at this
  have he (i : ℕ) (hi : i ≤ N) : X (f i) = i*(f i).length := (ht i hi).2.2.2.2.1
  refine ⟨N,f,?_,by rw [he 0 (by omega),zero_mul],(he N le_rfl).ge,?_⟩
  · intro i hi
    obtain ⟨hs,ha,hl,hz,hx,hy⟩ := ht i hi
    refine ⟨hs,ha,by omega,hz,?_⟩
    rw [hx]
    linarith only [Nat.mul_le_mul_right (f i).length hy]
  · intro i hi
    unfold step
    rw [he i (by omega),he (i+1) (by omega)]
    constructor
    · nlinarith only [Nat.zero_le ((f i).length*(f (i+1)).length)]
    · exact le_of_eq (by ring)

theorem blind_bound {A : Set ℕ} (h : blind A) : width A 4 :=
  upper_cut (by decide : 59 < 3*(4+1)^2) (blind_reaches h)

theorem blind_optimal {A : Set ℕ} (h : blind A)
    (h0 : ∀ x ∈ A, ∀ y ∈ A, x < y → x+4 ≤ y) :
    width A 4 ∧ ∀ k < 4, ¬width A k := by
  refine ⟨blind_bound h,?_⟩
  intro k hk hh
  obtain ⟨d,hd,h1,h2⟩ := hh 1
  obtain ⟨y,x,hy,hx,_,_,he⟩ := (mem_iff _ _).mp hd 0
  have := h0 x hx y hy (by omega)
  omega

end Erdos332.Signal

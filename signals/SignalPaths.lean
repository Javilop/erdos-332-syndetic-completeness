import SignalCriterion

/-! A condition on the geometry of the count statistics. No specified
centre is tested. Edges allow upward increments of at most one. -/
namespace Erdos332.Signal

set_option autoImplicit false

def X (xs : List ℕ) := xs.length*rise xs - census xs xs.length

def Y (xs : List ℕ) :=
  2*area xs + xs.length^2*rise xs - (2*xs.length+1)*census xs xs.length

def vertex (A : Set ℕ) (p q N : ℕ) (xs : List ℕ) : Prop :=
  let L := xs.length
  xs.Pairwise (· < ·) ∧ (∀ x ∈ xs, x ∈ A) ∧ N < L ∧ rise xs ≤ 2*L ∧
  q*(4*Y xs*L + L^2) ≤ q*(4*(X xs)^2) + p*L^2

def step (xs ys : List ℕ) : Prop :=
  X xs * ys.length ≤ X ys * xs.length ∧
  X ys * xs.length ≤ (X xs + xs.length)*ys.length

/-- At every sample floor N the zero component reaches height N. -/
def reaches (A : Set ℕ) (p q : ℕ) : Prop :=
  ∀ N : ℕ, ∃ (k : ℕ) (f : ℕ → List ℕ), (∀ i ≤ k, vertex A p q N (f i)) ∧
    X (f 0) = 0 ∧ N * (f k).length ≤ X (f k) ∧ ∀ i < k, step (f i) (f (i+1))

def node (A : Set ℕ) (M N : ℕ) (xs : List ℕ) := vertex A (M^2) 1 N xs

def connected (A : Set ℕ) (M : ℕ) := reaches A (M^2) 1

theorem moments {xs : List ℕ} (hs : xs.Pairwise (· < ·)) :
    X xs = 2*mass (scan xs.length xs) ∧ Y xs = 2*energy (scan xs.length xs) := by
  obtain ⟨_,hh⟩ := first_two hs
  have he := third hs
  unfold X Y
  rw [← hh,he,Nat.add_sub_cancel_left,Nat.add_sub_cancel_left]
  exact ⟨rfl,rfl⟩

theorem crossing {A : Set ℕ} {p q : ℕ} (h : reaches A p q)
    (N j : ℕ) (hj : j ≤ 2*N) :
    ∃ xs : List ℕ, vertex A p q N xs ∧ 2*X xs ≤ j*xs.length+xs.length ∧
      j*xs.length ≤ 2*X xs+xs.length := by
  obtain ⟨k,f,hf,h0,hk,hs⟩ := h N
  let P (i : ℕ) := j*(f i).length ≤ 2*X (f i)+(f i).length
  have ex : ∃ i : ℕ, P i := by
    refine ⟨k,?_⟩
    unfold P
    linarith only [hk,Nat.mul_le_mul_right (f k).length hj,Nat.zero_le (f k).length]
  classical
  have hmk : Nat.find ex ≤ k := by
    apply Nat.find_min'
    unfold P
    linarith only [hk,Nat.mul_le_mul_right (f k).length hj,Nat.zero_le (f k).length]
  refine ⟨f (Nat.find ex),hf _ hmk,?_,Nat.find_spec ex⟩
  rcases hmn : Nat.find ex with _ | i
  · rw [h0]; omega
  · have hl : i < Nat.find ex := by omega
    have hh := Nat.find_min ex hl
    unfold P at hh
    have hx : 0 < (f i).length := (Nat.zero_le _).trans_lt (hf i (by omega)).2.2.1
    have he := (hs i (by omega)).2
    apply Nat.le_of_mul_le_mul_right _ hx
    have hg : 2*X (f i)+(f i).length ≤ j*(f i).length := by omega
    linarith only [he,Nat.mul_le_mul_right (f (i+1)).length hg]

theorem square_control {x y l : ℕ} (h1 : x ≤ y+l) (h2 : y ≤ x+l) :
    x^2+y^2 ≤ l^2+2*x*y := by
  rcases Nat.le_total x y with h|h
  · obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le h
    have ht := Nat.pow_le_pow_left (show t ≤ l by omega) 2
    linarith
  · obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le h
    have ht := Nat.pow_le_pow_left (show t ≤ l by omega) 2
    linarith

theorem crossing_mass {A : Set ℕ} {M N b p q : ℕ} {xs : List ℕ}
    (hc : p < q*(M+1)^2) (ha : vertex A p q N xs)
    (j : ℕ) (hj : j = 2*b+M+1)
    (h1 : 2*X xs ≤ j*xs.length+xs.length) (h2 : j*xs.length ≤ 2*X xs+xs.length) :
    xs.length ≤ 2*q*(M+1)^2 * near b M (scan xs.length xs) := by
  obtain ⟨hs,_,hl,hz,hv⟩ := ha
  obtain ⟨h0,_⟩ := first_two hs
  obtain ⟨hx,hy⟩ := moments hs
  have hcap : 2*(scan xs.length xs).length ≤ xs.length := by omega
  have hb : (M+1)^2 ≤ j^2 := Nat.pow_le_pow_left (by omega) 2
  obtain ⟨r,hr⟩ := Nat.exists_eq_add_of_le hcap
  have hd := Nat.mul_le_mul_right r hb
  have hu : 4*j*X xs+(M+1)^2*xs.length ≤ 4*Y xs+j^2*xs.length+
      2*(M+1)^2*near b M (scan xs.length xs) := by
    have hh := lower_sum hj (scan xs.length xs)
    have hxr := congrArg (fun x : ℕ => j*x) hx
    have he := congrArg (fun t : ℕ => (M+1)^2*t) hr
    have hf := congrArg (fun t : ℕ => j^2*t) hr
    linarith only [hh,hxr,hy,hd,he,hf]
  have hw := square_control h1 h2
  apply Nat.le_of_mul_le_mul_right _ (show 0 < xs.length by omega)
  have hf := Nat.mul_le_mul_right (xs.length^2) (show p+1 ≤ q*(M+1)^2 from hc)
  linarith only [Nat.mul_le_mul_right (q*xs.length) hu,Nat.mul_le_mul_left q hw,hv,hf]

end Erdos332.Signal

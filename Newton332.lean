import Local332

namespace Erdos332.Rise.Separation

def quad (A B R i : ℤ) := A+i*B+i^2*R

private theorem interpolate {x : ℕ → ℤ} {m : ℕ} (ht :
    ∀ i, i+3 ≤ m → x (i+3) - 3*x (i+2) + 3*x (i+1) - x i = 0)
    {A B R : ℤ} (h0 : 2*x 0 = quad A B R 0)
    (h1 : 2*x 1 = quad A B R 1) (h2 : 2*x 2 = quad A B R 2)
    (j : ℕ) (hj : j ≤ m) : 2*x j = quad A B R j := by
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    match j with
    | 0 => exact h0
    | 1 => exact h1
    | 2 => exact h2
    | i+3 =>
      have t := ht i hj
      have u := ih i (by omega) (by omega)
      have v := ih (i+1) (by omega) (by omega)
      have w := ih (i+2) (by omega) (by omega)
      unfold quad at u v w ⊢
      push_cast at u v w ⊢
      linarith only [t,u,v,w]

private theorem impossible {A B R n C D E : ℤ} (hn : 1≤n) (he : 1000*E ≤ n)
    (hp : 0 < B+R)
    (h : ∀ i : ℤ, 0 ≤ i → i ≤ 4*n → |(quad A B R i)^2-(C+i*D)| ≤ 4*E) : False := by
  obtain ⟨i0,j0⟩ := abs_le.mp (h 0 le_rfl (by omega))
  obtain ⟨i1,j1⟩ := abs_le.mp (h n (by omega) (by omega))
  obtain ⟨i2,j2⟩ := abs_le.mp (h (2*n) (by omega) (by omega))
  obtain ⟨i3,j3⟩ := abs_le.mp (h (3*n) (by omega) (by omega))
  obtain ⟨i4,j4⟩ := abs_le.mp (h (4*n) (by omega) (by omega))
  unfold quad at i0 j0 i1 j1 i2 j2 i3 j3 i4 j4
  have hp2 : n ≤ n^2 := by nlinarith
  have h4 : 24*n^4*R^2 ≤ 64*E := by
    linarith only [j0,i1,j2,i3,j4]
  have hr : R=0 := by
    by_contra ht
    have hs : 1 ≤ R^2 := by rcases lt_or_gt_of_ne ht with h|h <;> nlinarith
    have hh : n ≤ n^4 := by nlinarith only [hp2,hn,sq_nonneg (n^2-1)]
    nlinarith only [mul_le_mul_of_nonneg_left hs (by omega : 0≤n^4),h4,he,hn,hh]
  subst R
  have h2 : 2*n^2*B^2 ≤ 16*E := by linarith only [j0,i1,j2]
  have hb : 1 ≤ B^2 := by nlinarith
  nlinarith only [mul_le_mul_of_nonneg_left hb (sq_nonneg n),h2,hp2,hn,he]

theorem near_square {x : ℕ → ℤ} {n : ℕ} {D E C : ℤ} (hn : 1≤n)
    (he : 1000*E ≤ (n : ℤ)) (hd : (n : ℤ) ≤ D) (hD : 1000000*D ≤ (n : ℤ)^5)
    (hx : ∀ i, i ≤ 6*n → 0 < x i)
    (h : ∀ i : ℕ, i ≤ 6*n → |(x i)^2-(C+(i : ℤ)*D)| ≤ E) : False := by
  have hE := abs_nonneg _ |>.trans (h 0 (by omega))
  have hi {i j : ℕ} (hij : i < j) (hj : j ≤ 6*n) : x i < x j := by
    have h₁ := (abs_le.mp (h i (by omega))).2
    have h₂ := (abs_le.mp (h j hj)).1
    have hm := mul_le_mul_of_nonneg_right (show (i:ℤ)+1 ≤ j by omega) (by omega : 0≤D)
    by_contra hno
    nlinarith only [hx j hj,h₁,h₂,hm,he,hd, (by omega : 1≤(n:ℤ)),
      (by omega : x j ≤ x i)]
  let y (i : ℕ) := x (2*n+i)
  let r := C + 2*(n:ℤ)*D
  have hy (i : ℕ) (h' : i ≤ 4*n) : |(y i)^2-(r+(i:ℤ)*D)| ≤ E := by
    have heq : r+(i:ℤ)*D = C+((2*n+i:ℕ):ℤ)*D := by unfold r; push_cast;ring
    rw [heq]
    exact h _ (by omega)
  have ht (i : ℕ) (hj : i+3 ≤ 4*n) : y (i+3)-3*y (i+2)+3*y (i+1)-y i=0 := by
    have hm : (n:ℤ)*D ≤ (y i)^2 := by
      have hc := (abs_le.mp (h 0 (by omega))).2
      have hyi := (abs_le.mp (hy i (by omega))).1
      unfold r at hyi
      push_cast at hc
      nlinarith only [hc,hyi,sq_nonneg (x 0),mul_nonneg (Int.natCast_nonneg i) (by omega : 0≤D),
        mul_le_mul_of_nonneg_right (by omega : 1≤(n:ℤ)) (by omega : 0≤D),he,hd]
    have hx' : 0 < y i := hx _ (by omega)
    have hy' : (n:ℤ) ≤ y i := by
      nlinarith only [hm,hd,hx',Int.natCast_nonneg n]
    apply local_third (by omega : 1 ≤ (n:ℤ)) hx' (he.trans hy')
      (hi (show 2*n+i < 2*n+(i+1) by omega) (by omega)).le
      (hi (show 2*n+(i+1) < 2*n+(i+2) by omega) (by omega)).le
      (hi (show 2*n+(i+2) < 2*n+(i+3) by omega) (by omega)).le hm hD
      (by omega) (hy i (by omega))
    · have h' := hy (i+1) (by omega)
      push_cast at h'
      convert h' using 3; ring
    · have h' := hy (i+2) (by omega)
      push_cast at h'
      convert h' using 3; ring
    · have h' := hy (i+3) hj
      push_cast at h'
      convert h' using 3; ring
  let A := 2*y 0
  let R := y 2 - 2*y 1 + y 0
  let B := 2*(y 1-y 0) - R
  have hB : 0 < B+R := by
    have hl : y 0 < y 1 := hi (by omega : 2*n+0 < 2*n+1) (by omega)
    unfold B
    omega
  apply impossible (by omega : 1≤(n:ℤ)) he hB (C := 4*r) (D := 4*D)
  intro j hj hj'
  obtain ⟨i,rfl⟩ := Int.eq_ofNat_of_zero_le hj
  have ib : i ≤ 4*n := by omega
  have hp := interpolate ht (A := A) (B := B) (R := R)
    (by unfold quad A B R;ring) (by unfold quad A B R;ring) (by unfold quad A B R;ring) i ib
  rw [← hp]
  obtain ⟨u,v⟩ := abs_le.mp (hy i ib)
  rw [abs_le]
  constructor <;> linarith only [u,v]

end Erdos332.Rise.Separation

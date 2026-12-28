import Criterion

/- A structural sufficient condition for Erdos 332. At each level
   either side branches into all lifts of its occupied residues.
   No test on differences from the input A is used in this condition. -/

namespace Erdos332
namespace Lifts
open Set

def Full (X : Set ℤ) (m n : ℤ) : Prop :=
  ∀ x ∈ X, ∀ u : ℤ, m ∣ x - u → ∃ x' ∈ X, n ∣ x' - u

def Covers (X Y : Set ℤ) (n : ℤ) : Prop :=
  ∀ d : ℤ, ∃ x ∈ X, ∃ y ∈ Y, n ∣ x - y - d

theorem step {X Y : Set ℤ} {m n : ℤ}
    (h : Covers X Y m) (q : Full X m n ∨ Full Y m n) :
    Covers X Y n := by
  intro d
  obtain ⟨x, hx, y, hy, hv⟩ := h d
  rcases q with q | q
  · obtain ⟨u, hu, hg⟩ := q x hx (y + d) (by rwa [← sub_sub])
    exact ⟨u, hu, y, hy, by rwa [sub_sub]⟩
  · obtain ⟨v, hV, hg⟩ := q y hy (x - d) (by
      rw [show y - (x - d) = -(x - y - d) by omega]
      exact Int.dvd_neg.mpr hv)
    refine ⟨x, hx, v, hV, ?_⟩
    rw [show x - v - d = -(v - (x - d)) by omega]
    exact Int.dvd_neg.mpr hg

theorem tower {X Y : Set ℤ} {s : ℕ → ℤ}
    (hx : X.Nonempty) (hy : Y.Nonempty) (h0 : s 0 = 1)
    (k : ℕ) (h : ∀ i < k, Full X (s i) (s (i+1)) ∨ Full Y (s i) (s (i+1))) :
    Covers X Y (s k) := by
  induction k with
  | zero =>
    obtain ⟨x, hX⟩ := hx
    obtain ⟨y, hY⟩ := hy
    rw [h0]
    exact fun _ => ⟨x, hX, y, hY, one_dvd _⟩
  | succ k ih => exact step (ih fun i hi => h i (by omega)) (h k (by omega))


theorem nowrap {X Y : Set ℤ} {m R : ℤ}
    (h : Covers X Y m) (hX : ∀ x ∈ X, 0 ≤ x ∧ x < m)
    (hY : ∀ y ∈ Y, 0 ≤ y ∧ y + R < m)
    (d : ℤ) (hd : 0 ≤ d) (hd' : d ≤ R) :
    ∃ x ∈ X, ∃ y ∈ Y, x - y = d := by
  obtain ⟨x, hx, y, hy, hv⟩ := h d
  have xB := hX x hx
  have yB := hY y hy
  have e := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hv (by omega)
  exact ⟨x, hx, y, hy, by omega⟩

def Occupied (A : Set ℕ) (t : ℕ) (c x : ℤ) : Prop :=
  ∃ a ∈ A, t ≤ a ∧ (t : ℤ) + c*x ≤ (a : ℤ) ∧ (a : ℤ) < (t : ℤ) + c*x + c

def Towers (A : Set ℕ) (c : ℤ) : Prop :=
  ∀ (R : ℤ) (N : ℕ), 0 ≤ R →
  ∃ (s : ℕ → ℤ) (k t : ℕ) (X Y : Set ℤ),
    N ≤ t ∧ X.Nonempty ∧ Y.Nonempty ∧ s 0 = 1 ∧
    (∀ i < k, Full X (s i) (s (i+1)) ∨ Full Y (s i) (s (i+1))) ∧
    (∀ x ∈ X, 0 ≤ x ∧ x < s k ∧ Occupied A t c x) ∧
    (∀ y ∈ Y, 0 ≤ y ∧ y + R < s k ∧ Occupied A t c y)

theorem adjacent {A : Set ℕ} {c : ℤ} (h : Towers A c)
    (N : ℕ) {d : ℤ} (hd : 0 ≤ d) :
    ∃ a b : ℕ, a ∈ A ∧ b ∈ A ∧ N ≤ a ∧ N ≤ b ∧
       c*d-c < (a : ℤ) - b ∧ (a : ℤ) - b < c*d+c := by
  obtain ⟨s,k,t,X,Y,ht,hx,hy,h0,hs,hX,hY⟩ := h d N hd
  have hc := tower hx hy h0 k hs
  obtain ⟨x, xl, y, yl, he⟩ :=
    nowrap (R := d) hc (fun i hi => ⟨(hX i hi).1,(hX i hi).2.1⟩)
      (fun i hi => ⟨(hY i hi).1,(hY i hi).2.1⟩) d hd le_rfl
  obtain ⟨a, ha, hat, ha₁, ha₂⟩ := (hX x xl).2.2
  obtain ⟨b, hb, hbt, hb₁, hb₂⟩ := (hY y yl).2.2
  rw [← he, Int.mul_sub]
  exact ⟨a, b, ha, hb, by omega, by omega, by omega, by omega⟩


theorem adjacent_signed {A : Set ℕ} {c : ℤ} (h : Towers A c)
    (N : ℕ) (d : ℤ) :
    ∃ a b : ℕ, a ∈ A ∧ b ∈ A ∧ N ≤ a ∧ N ≤ b ∧
       c*d-c < (a : ℤ) - b ∧ (a : ℤ) - b < c*d+c := by
  by_cases hd : 0 ≤ d
  · exact adjacent h N hd
  obtain ⟨a,b,ha,hb,hNa,hNb,hl,hr⟩ :=
    adjacent h N (d := -d) (by omega)
  rw [Int.mul_neg] at hl hr
  exact ⟨b,a,hb,ha,hNb,hNa,by omega,by omega⟩

theorem gaps {A : Set ℕ} {c : ℤ} (hc : 0 < c) (h : Towers A c) :
    ∀ (N : ℕ) (z : ℤ), window A (3*c-2).toNat N z := by
  intro N z
  let w := z + 2*c - 2
  obtain ⟨a,b,ha,hb,hNa,hNb,hl,hr⟩ := adjacent_signed h N (w / c)
  have he := Int.mul_ediv_add_emod w c
  have hn := Int.emod_nonneg w (by omega : c ≠ 0)
  have hm := Int.emod_lt_of_pos w hc
  exact ⟨a,b,ha,hb,hNa,hNb,by dsimp [w] at *; omega,by dsimp [w] at *; omega⟩

def answer (A : Set ℕ) : Prop := ∃ c : ℤ, 0 < c ∧ Towers A c

theorem erdos_332 (A : Set ℕ) : answer A → HasBoundedGaps (D_A A) := by
  rintro ⟨c,hc,h⟩
  apply (tails_iff A).mp
  exact ⟨(3*c-2).toNat, by omega, gaps hc h⟩

#print axioms step
#print axioms tower
#print axioms nowrap
#print axioms adjacent
#print axioms adjacent_signed
#print axioms gaps
#print axioms erdos_332

end Lifts
end Erdos332

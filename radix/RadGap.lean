import RadStep

/-! The exact update for arbitrary wider gaps between neighboring centers. -/
namespace Erdos332.Radix
open Erdos332.Orbit
set_option autoImplicit false

variable {p m R h : ℕ} {S : Set ℕ} {X : Set ℤ}

structure Top (S : Set ℕ) (R : ℕ) : Prop where
  mem : R ∈ S
  max : ∀ {i}, i ∈ S → i ≤ R

structure Peak (X : Set ℤ) (h : ℕ) : Prop where
  enclose : ∀ j : ℤ, ∃ l ∈ X, ∃ r ∈ X, l ≤ j ∧ j < r ∧ r-l ≤ (h : ℤ)
  gap : ∃ l : ℤ, ∀ x ∈ X, x ≤ l ∨ l+(h:ℤ) ≤ x

private theorem central (t : Tile p S) (u : Top S R) (g : lap (p+p) S m)
    {j : ℤ} (hj : -(R:ℤ) ≤ j) (hk : j ≤ R) :
    ∃ a ∈ S, ∃ b ∈ S, j ≤ (a:ℤ)-b ∧ (a:ℤ)-b < j+m := by
  obtain ⟨d,⟨a,ha,b,hb,x,_,he⟩,hl,hr⟩ := g j
  by_cases hu : (R:ℤ) < d
  · exact ⟨R,u.mem,0,t.start,by omega,by omega⟩
  have := t.lt u.mem
  have := u.max ha
  have := u.max hb
  have h0 : x = 0 := by
    rcases lt_trichotomy x 0 with hx|hx|hx
    · have h' := mul_le_mul_of_nonneg_left (show x ≤ -1 by omega)
        (show (0:ℤ) ≤ ↑(p+p) by omega)
      rw [mul_neg_one] at h'
      omega
    · exact hx
    have h' := mul_le_mul_of_nonneg_left (show 1 ≤ x by omega)
      (show (0:ℤ) ≤ ↑(p+p) by omega)
    rw [mul_one] at h'
    omega
  rw [h0,mul_zero] at he
  exact ⟨a,ha,b,hb,by omega,by omega⟩

private theorem at_center (t : Tile p S) (u : Top S R) (g : lap (p+p) S m)
    {j x : ℤ} (hx : x ∈ X) (hl : (p:ℤ)*x-R ≤ j) (hr : j ≤ p*x+R) :
    ∃ d : ℤ, mark p S X d ∧ j ≤ d ∧ d < j + (m : ℤ) := by
  obtain ⟨a,ha,b,hb,h1,h2⟩ := central t u g (j:=j-p*x) (by omega) (by omega)
  exact ⟨_,⟨a,ha,b,hb,x,hx,rfl⟩,by omega,by omega⟩

theorem span_upper (t : Tile p S) (u : Top S R) (k : Peak X h) (g : lap (p+p) S m)
    (hm : p*h ≤ m+2*R) : spanOK p S X m := by
  intro j
  obtain ⟨l,hl,r,hr,h1,h2,h3⟩ := k.enclose (j/p)
  have hp := t.pos
  have := Int.emod_add_mul_ediv j (p:ℤ)
  have := Int.emod_nonneg j (show (p:ℤ) ≠ 0 by omega)
  have := Int.emod_lt_of_pos j (show (0:ℤ) < p by omega)
  have hp' : (0:ℤ) ≤ p := by omega
  have h4 := mul_le_mul_of_nonneg_left h1 hp'
  have h5 := mul_le_mul_of_nonneg_left (show j/(p:ℤ)+1 ≤ r by omega) hp'
  rw [mul_add,mul_one] at h5
  by_cases hx : j ≤ p*l+R
  · exact at_center t u g hl (by omega) hx
  by_cases hy : p*r-(R:ℤ) ≤ j
  · exact at_center t u g hr hy (by omega)
  have h6 := mul_le_mul_of_nonneg_left h3 hp'
  rw [mul_sub] at h6
  zify at hm
  exact ⟨_,⟨0,t.start,R,u.mem,r,hr,rfl⟩,by omega,by omega⟩

theorem span_lower (u : Top S R) (k : Peak X h) (g : spanOK p S X m) :
    p*h ≤ m+2*R := by
  obtain ⟨l,hl⟩ := k.gap
  obtain ⟨d,⟨a,ha,b,hb,x,hx,he⟩,h1,h2⟩ := g (p*l+R+1)
  have := u.max ha
  have := u.max hb
  have hp : (0:ℤ) ≤ p := by omega
  rcases hl x hx with h3|h3
  · have := mul_le_mul_of_nonneg_left h3 hp
    omega
  have hh := mul_le_mul_of_nonneg_left h3 hp
  rw [mul_add] at hh
  zify
  omega

theorem span_exact (t : Tile p S) (u : Top S R) (k : Peak X h) (hh : 2 ≤ h) :
    spanOK p S X m ↔ lap (p+p) S m ∧ p*h ≤ m+2*R := by
  constructor
  · intro g
    obtain ⟨l,hl⟩ := k.gap
    have hx : l+1 ∉ X := fun hz => by have := hl _ hz;omega
    exact ⟨g.hole t hx,span_lower u k g⟩
  exact fun q => span_upper t u k q.1 q.2

theorem Top.update {r : ℕ} {E : Set ℕ} (u : Top S R) (v : Top E r) :
    Top (join p S E) (p*r+R) := by
  refine ⟨⟨r,v.mem,R,u.mem,rfl⟩,?_⟩
  rintro _ ⟨e,he,a,ha,rfl⟩
  exact Nat.add_le_add (Nat.mul_le_mul_left p (v.max he)) (u.max ha)

theorem exact_single {b : ℕ} {E : Set ℕ} (t : Tile p S) (u : Top S R)
    (k : Peak (residues b E) h) (hh : 2 ≤ h) :
    lap (p*b) (join p S E) m ↔ lap (p+p) S m ∧ p*h ≤ m+2*R :=
  step_lap.trans (span_exact t u k hh)

theorem exact_double {b : ℕ} {E : Set ℕ} (t : Tile p S) (u : Top S R)
    (k : Peak (residues (b+b) E) h) (hh : 2 ≤ h) :
    lap (p*b+p*b) (join p S E) m ↔ lap (p+p) S m ∧ p*h ≤ m+2*R :=
  step_pad.trans (span_exact t u k hh)

end Erdos332.Radix

import PatchDigits

namespace Erdos332.Patch
open Set
open scoped Classical
noncomputable section
set_option autoImplicit false

def slab (p d : ℕ) : Set ℕ := {a | ∃ l ∈ fan p d, a = 3^d + l}

def stack (fire : ℕ → Prop) (floorD : ℕ → ℕ) : Set ℕ :=
  {a | ∃ d, fire d ∧ a ∈ slab (floorD d) d}

theorem extent {p d x : ℕ} (h : x ∈ slab p d) : 3^d ≤ x ∧ 2*x < 3*3^d := by
  obtain ⟨l,hl,rfl⟩ := h
  have := shortFan hl
  omega

theorem separate {p q d e x y : ℕ} (h : x ∈ slab p d) (g : y ∈ slab q e)
    (lt : d < e) : x + 3^d < y := by
  have hx := (extent h).2
  have hy := (extent g).1
  have hd : (3:ℕ)^(d+1) ≤ 3^e := Nat.pow_le_pow_right (by decide) lt
  rw [pow_succ] at hd
  omega

theorem high {n j p d a : ℕ} (hj : 0 < j) (h : B n*j+a ∈ slab p d) : n+1 ≤ d := by
  by_contra! hle
  have hy := (extent h).2
  have ht := Nat.le_mul_of_pos_right (B n) hj
  have hu : (3:ℕ)^(d+1) ≤ B n := Nat.pow_le_pow_right (by decide) hle
  rw [pow_succ] at hu
  omega

theorem same {n j p d q e a b : ℕ} (hj : 0 < j) (ha : a < B n) (hb : b < B n)
    (h : B n*j+a ∈ slab p d) (g : B n*j+b ∈ slab q e) : d = e := by
  rcases lt_trichotomy d e with hde|rfl|hed
  · have h1 := separate h g hde
    have h2 : B n ≤ 3^d := Nat.pow_le_pow_right (by decide) (high hj h)
    omega
  · rfl
  · have h1 := separate g h hed
    have h2 : B n ≤ 3^e := Nat.pow_le_pow_right (by decide) (high hj g)
    omega

/-- A nonempty aligned block in a slab has precisely its free low digits. -/
theorem slice {n j p d a : ℕ} (hj : 0 < j) (ha : a < B n) (h : B n*j+a ∈ slab p d) :
    a ∈ fan p (n+1) ∧ ∀ b ∈ fan p (n+1), B n*j+b ∈ slab p d := by
  have hd := high hj h
  obtain ⟨x,hx,he⟩ := h
  obtain ⟨z,hz,l,hl,rfl⟩ := (splitFan hd x).mp hx
  have hb : B n ∣ 3^d + z :=
    Nat.dvd_add (pow_dvd_pow _ hd)
      (dvd_trans (pow_dvd_pow _ (le_max_right p (n+1))) (divFan hz))
  obtain ⟨i,hi⟩ := hb
  have ht : 2*l < B n := shortFan hl
  have e : j = i := by
    rcases lt_trichotomy j i with hji|e|hij
    · have hle := Nat.mul_le_mul_left (B n) hji
      rw [Nat.mul_succ] at hle
      omega
    · exact e
    · have hle := Nat.mul_le_mul_left (B n) hij
      rw [Nat.mul_succ] at hle
      omega
  subst i
  have el : a = l := by omega
  subst a
  exact ⟨hl,fun b hb => ⟨z+b,(splitFan hd _).mpr ⟨z,hz,b,hb,rfl⟩,by omega⟩⟩

theorem small_core {f : ℕ → Prop} {p : ℕ → ℕ} {n j a : ℕ} (hj : 0 < j) (ha : a < B n)
    (h : B n*j+a ∈ stack f p) : 2*a < B n := by
  obtain ⟨d,_,hd⟩ := h
  exact shortFan (slice hj ha hd).1

theorem interior {f : ℕ → Prop} {p : ℕ → ℕ} {n j a : ℕ} (hj : 0 < j)
    (h : a ∈ patch (stack f p) n j) : a < B n := by
  rcases h.2 with he|⟨b,hb,hx,hl⟩
  · exact he
  · have := small_core hj hb hx
    have := size n
    omega

/-- When a patch has two points, its floor is below the cut. In
particular its shape is determined just by the floor and the level. -/
theorem shape {f : ℕ → Prop} {p : ℕ → ℕ} {n : ℕ} {W : Set ℕ}
    (h : W ∈ deck (stack f p) n) :
    ∃ d, f d ∧ n+1 ≤ d ∧ p d ≤ n ∧ W = fan (p d) (n+1) := by
  obtain ⟨hr,j,hj,rfl⟩ := h
  obtain ⟨a,ha,b,hb,hab⟩ := hr
  have ha' := interior hj ha
  obtain ⟨d,fd,hd⟩ := ha.1
  have eq : patch (stack f p) n j = fan (p d) (n+1) := by
    ext x
    constructor
    · intro hx
      have hx' := interior hj hx
      obtain ⟨e,_,he⟩ := hx.1
      have de := same hj ha' hx' hd he
      subst e
      exact (slice hj hx' he).1
    · intro hx
      have ht : 2*x < B n := shortFan hx
      exact ⟨⟨d,fd,(slice hj ha' hd).2 x hx⟩,Or.inl (by omega)⟩
  refine ⟨d,fd,high hj hd,?_,eq⟩
  by_contra! hle
  rw [eq] at hb
  have : b = 0 := noFan hle hb
  omega

end
end Erdos332.Patch

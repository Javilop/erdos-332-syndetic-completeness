import RadLoop

/-! An obstruction on one circle excludes every sufficiently fine legal model. -/
namespace Erdos332.Radix
open Erdos332.Orbit hiding circle
set_option autoImplicit false

variable {p m N : ℕ} {S A B : Set ℕ}

def traceOK (A : Set ℕ) (N p : ℕ) (S : Set ℕ) :=
  ∀ x ≥ N, ∀ d < p, x ∈ A → x+d ∈ A → mark p S Set.univ (d : ℤ)

theorem traceOK.bound (t : Tile p S) (H : traceOK A N p S)
    (ht : test (bit A) (N+p) m) : lap p S m := by
  obtain ⟨q,hq,u,hu,hl,hc⟩ := remove_cap.mp ht
  apply lap.first t.pos
  intro j hj hjp
  by_cases hm : p < j.toNat+m
  · exact ⟨_,mark.zero t 1,by rw [mul_one];omega,by rw [mul_one];omega⟩
  obtain ⟨d,h1,h2,x,hx,ha,hb⟩ := late_pair hq hu hl hc N j.toNat (by omega)
  exact ⟨_,H x hx d (by omega) ha hb,by omega,by omega⟩

theorem traceOK.lower (t : Tile p S) (H : traceOK A N p S)
    (hw : width A m) : lap p S m :=
  H.bound t ((sharp A m).mpr hw _)

theorem amass {x d i j a b : ℕ} (hi : x = p*i+b) (hj : x+d = p*j+a) :
    (d : ℤ) = (a : ℤ)-b+p*((j : ℤ)-i) := by
  have he : p*i+b+d = p*j+a := hi ▸ hj
  rw [mul_sub]
  zify at he
  omega

theorem joined_single (p : ℕ) (S B : Set ℕ) :
    traceOK (join p S B) 0 p S := by
  rintro x _ d _ ⟨i,_,b,hb,hi⟩ ⟨j,_,a,ha,hj⟩
  exact ⟨a,ha,b,hb,_,trivial,amass hi hj⟩

theorem joined_double (t : Tile p S) (hna : ¬touch B) :
    traceOK (join p S B) 0 (p+p) S := by
  rintro x _ d hd ⟨i,hi,b,hb,hx⟩ ⟨j,hj,a,ha,hy⟩
  have h1 := t.lt ha
  have h2 := t.lt hb
  have hlow : i ≤ j := by
    by_contra! h
    have hh := Nat.mul_le_mul_left p (show j+1 ≤ i from h)
    rw [Nat.mul_succ] at hh
    omega
  have hupp : j ≤ i+2 := by
    by_contra! h
    have hh := Nat.mul_le_mul_left p (show i+3 ≤ j from h)
    rw [Nat.mul_add,Nat.mul_succ,Nat.mul_two] at hh
    omega
  have hne : j ≠ i+1 := by rintro rfl; exact hna ⟨i,hi,hj⟩
  have he := amass hx hy
  rcases (show j=i ∨ j=i+2 by omega) with rfl|rfl
  · exact ⟨a,ha,b,hb,0,trivial,by rw [he]; ring⟩
  exact ⟨a,ha,b,hb,1,trivial,by rw [he];push_cast;ring⟩

end Erdos332.Radix

import Criterion
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
namespace Erdos332.Orbit
open scoped Classical
set_option autoImplicit false

/-! Each nonzero rotation of one cyclic colouring realizes every
ordered pair of colours. Two columns reserved per colour suffice
for nonvertical shifts. One column per pair handles vertical shifts. -/

variable {s i j a b d : ℕ}

def stride (s : ℕ) := 16 * (s*s)
def wheel (s : ℕ) := stride s * s
def high (s i : ℕ) := 6*(s*s) + s*i
def lane (s i j : ℕ) := 3*(s*s) + s*i + j

def special (s x : ℕ) : Prop :=
  x < s ∨ (3*(s*s) ≤ x ∧ x < 4*(s*s)) ∨ ∃ i < s, x = high s i

theorem stride_pos (hs : 0 < s) : 0 < stride s :=
  Nat.mul_pos (by decide) (Nat.mul_pos hs hs)

theorem wheel_pos (hs : 0 < s) : 0 < wheel s :=
  Nat.mul_pos (stride_pos hs) hs

theorem index_bounds (hi : i < s) : s ≤ s*s ∧ s*i < s*s :=
  ⟨Nat.le_mul_of_pos_left s (by omega),Nat.mul_lt_mul_of_pos_left hi (by omega)⟩

theorem special_bounds (ha : special s a) :
    a < 7*(s*s) ∧ (a < 4*(s*s) ∨ ∃ i < s, a = high s i) := by
  rcases ha with h|h|⟨t,ht,rfl⟩
  · have := index_bounds h
    omega
  · omega
  have := index_bounds ht
  exact ⟨by unfold high;omega,Or.inr ⟨t,ht,rfl⟩⟩

theorem unique_difference (hi : i < s) (ha : special s a) (hb : special s b)
    (e : a + high s i = b + i) : a = i := by
  obtain ⟨_,hbi⟩ := special_bounds hb
  obtain ⟨h0,_⟩ := index_bounds hi
  have h1 : 6*(s*s) ≤ high s i := Nat.le_add_right _ _
  rcases hbi with h|⟨t,ht,rfl⟩
  · omega
  have ht' := index_bounds ht
  have ha' : a < s := by
    rcases ha with h|h|⟨v,hv,rfl⟩
    · exact h
    · unfold high at e
      omega
    · unfold high at e
      omega
  have ee : a + s*i = i + s*t := by unfold high at e;omega
  have hz := congrArg (· % s) ee
  simpa only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha', Nat.mod_eq_of_lt hi] using hz

theorem eq_small (ha : a < d) (hb : b < d) (e : a ≡ b [MOD d]) : a = b := by
  change a % d = b % d at e
  rwa [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at e

theorem nonvertical (hi : i < s) (hd : d % stride s ≠ 0) :
    ∃ c < stride s, (c = i ∨ c = high s i) ∧ ¬ special s ((c+d) % stride s) := by
  obtain ⟨h0,h1⟩ := index_bounds hi
  have lo : i < stride s := by unfold stride;omega
  have up : high s i < stride s := by unfold high stride;omega
  by_cases ha : special s ((i+d) % stride s)
  · refine ⟨high s i,up,Or.inr rfl,fun hb => ?_⟩
    have hu := (special_bounds ha).1
    have hv := (special_bounds hb).1
    have e : (i+d) % stride s + high s i = (high s i+d) % stride s + i := by
      apply eq_small (d:=stride s) (by unfold high stride at *;omega)
        (by unfold stride at *;omega)
      unfold Nat.ModEq
      rw [Nat.mod_add_mod,Nat.mod_add_mod]
      congr 1
      omega
    have ht : i+d ≡ i+0 [MOD stride s] := by
      change (i+d) % stride s = (i+0) % stride s
      rw [unique_difference hi ha hb e,Nat.add_zero,Nat.mod_eq_of_lt lo]
    have := Nat.ModEq.add_left_cancel' i ht
    exact hd (by simpa only [Nat.ModEq,Nat.zero_mod] using this)
  exact ⟨i,lo,Or.inl rfl,ha⟩

end Erdos332.Orbit

import MixMargin

/-! A pair of pieces without late common digits has no recurrent cross-difference. -/
namespace Erdos332.DigitUnion
open Erdos332.Radix
open Erdos332.Orbit hiding circle
set_option autoImplicit false

namespace Family
variable {ι : Type} (f : Family ι) {i j : ι} {r n h m : ℕ}

def across (i j : ι) (d : ℤ) :=
  ∀ N : ℕ, ∃ x y : ℕ, x ∈ (f.part i).cantor ∧ y ∈ (f.part j).cantor ∧
    N ≤ x ∧ N ≤ y ∧ (x : ℤ)-y=d

theorem same_tail (h : From (fun k => ¬f.common i j k) r) {x : ℕ}
    (hi : x ∈ (f.part i).tail r) (hj : x ∈ (f.part j).tail r) : x=0 := by
  obtain ⟨len,hi⟩ := hi
  induction len generalizing r x with
  | zero => exact hi
  | succ len ih =>
    rw [System.finiteWord,((f.part i).valid r).split] at hi
    rw [System.tail_join,((f.part j).valid r).split] at hj
    have hu := ih (r:=r+1) (fun k hk => h k (by omega)) hj.1 hi.1
    have hv : x%f.base r = 0 := by
      by_contra! h'
      exact h r le_rfl ⟨_,Nat.pos_of_ne_zero h',hi.2,hj.2⟩
    change x / f.base r = 0 at hu
    have := Nat.mod_add_div x (f.base r)
    rw [hu,hv,mul_zero] at this
    omega

theorem active (hi : f.thin i) (hj : f.thin j) {d : ℤ} (ha : f.across i j d) :
    f.live i j := by
  by_contra h
  obtain ⟨a,hs⟩ := not_often h
  obtain ⟨b,hb⟩ := f.margins hi d.natAbs
  obtain ⟨c,hc⟩ := f.margins hj d.natAbs
  let k := a+b+c
  obtain ⟨x,y,hx,hy,hX,_,he⟩ := ha (f.P k)
  rw [f.split i k] at hx
  rw [f.split j k] at hy
  obtain ⟨u,hu,t,ht,rfl⟩ := hx
  obtain ⟨v,hv,s,hs',rfl⟩ := hy
  have hm := hb k (by unfold k;omega) t ht
  have hl := hc k (by unfold k;omega) s hs'
  have huv : u=v := by
    rcases lt_trichotomy u v with hlt|hEq|hgt
    · have hq := Nat.mul_le_mul_left (f.P k) (show u+1 ≤ v by omega)
      rw [Nat.mul_succ] at hq
      omega
    · exact hEq
    have hq := Nat.mul_le_mul_left (f.P k) (show v+1 ≤ u by omega)
    rw [Nat.mul_succ] at hq
    omega
  subst v
  have hz := f.same_tail (i:=i) (j:=j) (r:=k) (fun l h => hs l (by unfold k at *;omega)) hu hv
  rw [hz,mul_zero] at hX
  omega

end Family

end Erdos332.DigitUnion

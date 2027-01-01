import OrbShort
namespace Erdos332.Orbit
open scoped Classical
set_option autoImplicit false

variable {p H d W i j n b K : ℕ}

theorem middle (hp : 0 < p) (h : p ≤ H) (hH : p ∣ H)
    (n d : ℕ) (hd : d < 8*H*(W-1)) :
    ∃ i j b, H ≤ i ∧ i + H ≤ 8*H ∧ H ≤ j ∧ j + H ≤ 8*H ∧
        n ≡ i [MOD p] ∧ i + d = 8*H*b+j ∧ b < W := by
  let L := 8*H
  let r := n%p
  have hr : r < H := (Nat.mod_lt n hp).trans_le h
  have ht (z : ℕ) : n ≡ z * H + r [MOD p] := by
    obtain ⟨s,hs⟩ := hH
    change n%p = (z*H+n%p)%p
    rw [hs, mul_left_comm, add_comm, Nat.add_mul_mod_self_left, Nat.mod_mod]
  have hi : d/L < W-1 := Nat.div_lt_of_lt_mul hd
  have hw : 0 < W := Nat.zero_lt_of_lt (hi.trans_le (Nat.sub_le W 1))
  have hdiv : d/L+1 < W := (Nat.succ_lt_succ hi).trans_eq (Nat.sub_add_cancel hw)
  have hb : d%L < 8*H := Nat.mod_lt d (by unfold L;omega)
  have he : 8*H*(d/L)+d%L=d := Nat.div_add_mod d L
  by_cases hu : d % L ≤ 4*H
  · exact ⟨1*H+r,1*H+r+d%L,d/L,by omega,by omega,by omega,by omega,ht 1,by omega,hi.trans_le (Nat.sub_le W 1)⟩
  refine ⟨5*H+r,5*H+r+d%L-8*H,d/L+1,by omega,by omega,by omega,by omega,ht 5,?_,hdiv⟩
  rw [Nat.mul_add,Nat.mul_one]
  omega

theorem carry (hK : p ∣ K) (hn : n ≡ i [MOD p]) (he : i+d = K*b+j) :
    n+d ≡ j [MOD p] := by
  apply (hn.add_right d).trans
  change (i+d) % p = j%p
  obtain ⟨t,ht⟩ := hK
  rw [he,ht,mul_assoc,add_comm,Nat.add_mul_mod_self_left]

variable {V : Type} [Fintype V] {E : V → V → Prop} {x y o : V}

theorem close_right (hc : connected E) (loop : link E o o p) (hp : 0 < p)
    (hK : p ∣ K) (h : link E o x n) (hi : n ≡ i [MOD p])
    (hl : i + Fintype.card V*p ≤ K) : link E x o (K-i) := by
  obtain ⟨a,ha,hm⟩ := return_phase hc hp h
  have hv : i+a ≡ i+(K-i) [MOD p] := by
    rw [Nat.add_sub_of_le (by omega)]
    exact ((hi.symm.add_right a).trans hm).trans
      (show 0%p = K%p by rw [Nat.mod_eq_zero_of_dvd hK,Nat.zero_mod])
  exact reach_right loop hp ha (by omega) (Nat.ModEq.add_left_cancel' i hv)

theorem one_slot (hc : connected E) (loop : link E o o p) (hp : 0 < p)
    (hK : p ∣ K) (h : link E o x n) (hi : n ≡ i [MOD p])
    (h1 : Fintype.card V*p ≤ i) (h2 : i + Fintype.card V*p ≤ K) :
    ∃ f, cycleAt E o K f ∧ f i = x := by
  obtain ⟨f,hf,he,_⟩ := visit_two (reach_left loop hp h h1 hi) (link.id E x)
    (close_right hc loop hp hK h hi h2)
  rw [show i+0+(K-i)=K by omega] at hf
  exact ⟨f,hf,he⟩

theorem two_slots (hc : connected E) (loop : link E o o p) (hp : 0 < p)
    (hK : p ∣ K) (h : link E o x n) (hi : n ≡ i [MOD p])
    (h1 : Fintype.card V*p ≤ i) (h2 : i+d+Fintype.card V*p ≤ K)
    (hl : link E x y d) : ∃ f, cycleAt E o K f ∧ f i = x ∧ f (i+d) = y := by
  obtain ⟨f,hf,he⟩ := visit_two (reach_left loop hp h h1 hi) hl
    (close_right hc loop hp hK (h.join hl) (hi.add_right d) h2)
  rw [show i+d+(K-(i+d))=K by omega] at hf
  exact ⟨f,hf,he⟩

end Erdos332.Orbit

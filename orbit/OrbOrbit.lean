import OrbCover

namespace Erdos332.Orbit
open scoped Classical
set_option autoImplicit false

variable {V : Type} [Fintype V] {E : V → V → Prop} {o x : V}
variable {p K W : ℕ} {z : ℕ → V}

theorem hosts.opposite (hh : hosts E o K W z) (hc : connected E) (loop : link E o o p)
    (hp : 0 < p) (hK : K = 8 * (Fintype.card V * p)) (b : ℕ) (hb : b < W)
    (x : V) : ∃ t, z t = x ∧ z (t+K*b) = x := by
  let H := Fintype.card V * p
  have hq : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨o⟩
  have hl : p ≤ H := Nat.le_mul_of_pos_left p hq
  have hH : p ∣ H := dvd_mul_left _ _
  have hv : p ∣ K := hK.symm ▸ dvd_mul_of_dvd_right hH 8
  obtain ⟨n,_,nx⟩ := hc o x
  let i := H+n%p
  have hn : n ≡ i [MOD p] := by
    change n%p = (H+n%p)%p
    rw [Nat.add_mod_mod,Nat.add_mod,Nat.mod_eq_zero_of_dvd hH,zero_add,Nat.mod_mod]
  have hi : H ≤ i := Nat.le_add_right _ _
  change K=8*H at hK
  have hu : i+H ≤ K := by have := Nat.mod_lt n hp;unfold i;omega
  let a : Fin K × V := (⟨i,by omega⟩,x)
  have ok : ticket E o K (a,a) := by
    obtain ⟨f,hf,hx⟩ := one_slot hc loop hp hv nx hn hi hu
    exact ⟨f,hf,hx,hx⟩
  obtain ⟨t,hx,hy⟩ := hh (a,a) (a,a) ok ok b hb (fun _ => rfl)
  exact ⟨K*t+i,hx,by rw [add_right_comm,←Nat.mul_add];exact hy⟩

def universal (E : V → V → Prop) (m : ℕ) (z : ℕ → V) :=
  repeats z (m+m) ∧ (∀ t, E (z t) (z (t+1))) ∧
  (∀ x y d, d ≤ m → link E x y d → ∃ t, z t = x ∧ z (t+d) = y) ∧
  ∀ x, ∃ t, z t = x ∧ z (t+m) = x

theorem universal_cycle [Nonempty V] (hc : connected E) :
    ∃ m, 0 < m ∧ m+m ≤ limitPeriod (Fintype.card V) ∧ ∃ z, universal E m z := by
  obtain ⟨o⟩ := ‹Nonempty V›
  let q := Fintype.card V
  have hq : 0 < q := Fintype.card_pos_iff.mpr ⟨o⟩
  obtain ⟨p,hp,hpq,hl⟩ := little_loop hc o
  let K := 8*(q*p)
  have hk : 0 < K := Nat.mul_pos (by decide) (Nat.mul_pos hq hp)
  have h : link E o o K := by
    rw [show K = p*(8*q) by unfold K;ring]
    exact hl.repeatN _
  let c := colours q K
  let b := 8*(c*c)*c
  have hs : 0 < c := Nat.mul_pos (Nat.mul_pos hk hq) (Nat.mul_pos hk hq)
  have hb : 1 < b := by
    have := index_bounds hs
    exact lt_of_lt_of_le (show 1 < 8*(c*c) by omega)
      (Nat.le_mul_of_pos_right _ hs)
  have hw : wheel c = b+b := by unfold b wheel stride;ring
  have he : K*b+K*b = K*wheel c := by rw [hw,Nat.mul_add]
  obtain ⟨z,hr,hed,hz⟩ := pool hk h
  refine ⟨K*b,Nat.mul_pos hk (by omega),he.le.trans (period_bound hpq),
    z,he.symm ▸ hr,hed,fun a v d hd hv => ?_,fun x => ?_⟩
  · have hb' : b < wheel c - 1 := by omega
    exact hz.cover hc hl hp rfl hv (hd.trans_lt (Nat.mul_lt_mul_of_pos_left hb' hk))
  exact hz.opposite hc hl hp rfl b (show b < wheel c by omega) x

end Erdos332.Orbit

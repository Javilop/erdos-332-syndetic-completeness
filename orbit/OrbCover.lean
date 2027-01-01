import OrbPool
import OrbPhase

namespace Erdos332.Orbit
open scoped Classical
set_option autoImplicit false

variable {V : Type} [Fintype V] {E : V → V → Prop} {o x y : V}
variable {p K W d : ℕ} {z : ℕ → V}

theorem hosts.cover (hh : hosts E o K W z) (hc : connected E) (loop : link E o o p)
    (hp : 0 < p) (hK : K = 8 * (Fintype.card V * p))
    (hxy : link E x y d) (hd : d < K*(W-1)) :
    ∃ t, z t = x ∧ z (t+d) = y := by
  let H := Fintype.card V*p
  have hq : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨o⟩
  have hl : p ≤ H := Nat.le_mul_of_pos_left p hq
  have hH : p ∣ H := dvd_mul_left _ _
  have hv : p ∣ K := hK.symm ▸ dvd_mul_of_dvd_right hH 8
  obtain ⟨n,_,nx⟩ := hc o x
  obtain ⟨i,j,b,hi,hu,hj,hv',hn,he,hb⟩ := middle hp hl hH n d
    (show d < 8 * H * (W-1) by rwa [hK] at hd)
  change K=8*H at hK
  rw [← hK] at hu hv' he
  have hi' : i < K := by omega
  have hj' : j < K := by omega
  let a : Fin K × V := (⟨i,hi'⟩,x)
  let c : Fin K × V := (⟨j,hj'⟩,y)
  have ex : ∃ t, z (K*t+i) = x ∧ z (K*(t+b)+j) = y := by
    by_cases hz : b=0
    · have hji : i+d = j := by simpa only [hz,mul_zero,zero_add] using he
      have ok : ticket E o K (a,c) := by
        obtain ⟨f,hf,hx,hy⟩ := two_slots hc loop hp hv nx hn hi
          (show i+d+H≤K by omega) hxy
        rw [hji] at hy
        exact ⟨f,hf,hx,hy⟩
      exact hh (a,c) (a,c) ok ok b hb (fun _ => rfl)
    have ok : ticket E o K (a,a) := by
      obtain ⟨f,hf,hx⟩ := one_slot hc loop hp hv nx hn hi hu
      exact ⟨f,hf,hx,hx⟩
    have ok' : ticket E o K (c,c) := by
      obtain ⟨f,hf,hy⟩ := one_slot hc loop hp hv (nx.join hxy) (carry hv hn he) hj hv'
      exact ⟨f,hf,hy,hy⟩
    exact hh (a,a) (c,c) ok ok' b hb (fun h => (hz h).elim)
  obtain ⟨t,hx,hy⟩ := ex
  exact ⟨K*t+i,hx,by rw [add_assoc,he,← add_assoc,← Nat.mul_add];exact hy⟩

def limitPeriod (q : ℕ) := (8*(q*q)) * wheel (colours q (8*(q*q)))

theorem limit_formula (q : ℕ) : limitPeriod q = 2^25*q^20 := by
  unfold limitPeriod wheel stride colours
  ring

theorem limit_mono {a b : ℕ} (h : a ≤ b) : limitPeriod a ≤ limitPeriod b := by
  rw [limit_formula,limit_formula]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h _)

theorem period_bound {p q : ℕ} (hle : p ≤ q) :
    8*(q*p) * wheel (colours q (8*(q*p))) ≤ limitPeriod q := by
  have e := Nat.mul_le_mul_left 8 (Nat.mul_le_mul_left q hle)
  have a := Nat.mul_le_mul_right q e
  have b := Nat.mul_le_mul a a
  exact Nat.mul_le_mul e (Nat.mul_le_mul (Nat.mul_le_mul_left 16 (Nat.mul_le_mul b b)) b)

end Erdos332.Orbit

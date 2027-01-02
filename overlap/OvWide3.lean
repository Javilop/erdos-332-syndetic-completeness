import OvWide1

/-! Mask support and explicit input. In every 129 cells of length N, keep
the first 64. This leaves an entire forbidden band of positive differences. -/
namespace Erdos332.Overlap.Cycle
open Finset
noncomputable section
set_option autoImplicit false

def stripes (N : ℕ) : Set ℕ := {a | (a/N)%129 < 64}

def mass (N d : ℕ) := ∑ t ∈ range N, ok (t/N) ((t+d)/N)

theorem mass_le (N d : ℕ) : mass N d ≤ N := by
  calc
    _ ≤ ∑ _ ∈ range N, 1 := sum_le_sum fun _ _ => by unfold ok;split <;> omega
    _ = _ := by simp

theorem mass_diag (N : ℕ) : mass N 0 = N := by
  have e : ∀ a, ok a a = 1 := by intro a;unfold ok far;split <;> omega
  simp [mass,e]

theorem slide (N d : ℕ) (hn : 0 < N) (s : ℕ) :
    (∑ t ∈ range N, ok ((t+s)/N) ((t+(s+d))/N)) = mass N d := by
  induction s with
  | zero => simp [mass]
  | succ s ih =>
    let f (t : ℕ) := ok ((t+s)/N) ((t+(s+d))/N)
    have edge : f N = f 0 := by
      unfold f
      rw [zero_add,zero_add,show N+s=s+1*N by omega,show N+(s+d)=(s+d)+1*N by omega,
        align _ _ _ hn,align _ _ _ hn]
      unfold ok far
      split_ifs <;> omega
    have e : (∑ t ∈ range (N+1), f t) = mass N d + f N :=
      (sum_range_succ f N).trans (congrArg (· + f N) ih)
    rw [sum_range_succ',edge] at e
    have w := Nat.add_right_cancel e
    refine Eq.trans ?_ w
    exact sum_congr rfl fun t _ => by
      unfold f
      rw [show t+(s+1) = t+1+s by omega,show t+(s+1+d)=t+1+(s+d) by omega]

theorem occurs (N d : ℕ) (hn : 0 < N) (hd : 0 < mass N d) :
    (d:ℤ) ∈ D_A (stripes N) := by
  obtain ⟨t,ht,hok⟩ : ∃ t < N, ¬far (t/N) ((t+d)/N) := by
    by_contra! h
    have e : mass N d = 0 := by
      exact sum_eq_zero fun t ht => by simp [ok,h t (mem_range.mp ht)]
    omega
  rw [Nat.div_eq_of_lt ht] at hok
  unfold far at hok
  rw [mem_iff]
  intro L
  let r := ((t+d)/N)%129
  let a := if r < 64 then 0 else 129-r
  let k := a + 129*L
  have lo : L ≤ k*N := by
    have := Nat.mul_le_mul_left k hn
    unfold k at *
    omega
  refine ⟨t+d+k*N,t+k*N,?_,?_,by omega,by omega,by omega⟩
  · change ((t+d+k*N)/N)%129 < 64
    rw [align _ _ _ hn]
    unfold k a r
    split <;> omega
  · change ((t+k*N)/N)%129 < 64
    rw [align _ _ _ hn,Nat.div_eq_of_lt ht]
    unfold k a r
    split <;> omega

theorem gap (N : ℕ) (hn : 0 < N) (d : ℤ)
    (low : (64*N:ℕ) ≤ d) (high : d ≤ (65*N:ℕ)) : d ∉ D_A (stripes N) := by
  intro hd
  obtain ⟨a,b,ha,hb,_,_,e⟩ := (mem_iff _ _).mp hd 0
  have L : (b+64*N)/N ≤ a/N := Nat.div_le_div_right (by omega)
  have U : a/N ≤ (b+65*N)/N := Nat.div_le_div_right (by omega)
  rw [align _ _ _ hn] at L U
  change (a/N)%129 < 64 at ha
  change (b/N)%129 < 64 at hb
  omega

end
end Erdos332.Overlap.Cycle

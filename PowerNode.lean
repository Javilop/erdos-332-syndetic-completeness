import PowerInterface

/-! A rational interval code. At each step choose adjacent rational
endpoints by a mediant with a prescribed weight. The lower endpoints
encode single integers in the differences of kth powers. -/
namespace Erdos332.Power
open Set

structure Node where
  p : ℕ
  q : ℕ
  u : ℕ
  v : ℕ

namespace Node
def start (k : ℕ) : Node :=
  let q := 64 + k
  ⟨q+1,q,q,q-1⟩

def slope (r : Node) (k : ℕ) : ℕ := k * r.p ^ (k-1)
def weight (r : Node) (k d : ℕ) : ℕ := r.slope k / (r.q*d) - 2
def step (r : Node) (k d : ℕ) : Node :=
  let a := r.weight k d
  ⟨a*r.p+r.u, a*r.q+r.v, (a-1)*r.p+r.u, (a-1)*r.q+r.v⟩

structure Good (r : Node) (k i : ℕ) : Prop where
  det : r.u * r.q = r.p * r.v + 1
  lo : r.q ≤ r.p
  aux : 0 < r.v
  small : r.v ≤ r.q
  scale : 64 * (i+1)^3 ≤ r.q
  large : k ≤ r.q

variable {k i d : ℕ} {r : Node}

lemma Good.pos (h : r.Good k i) : 0 < r.q := h.aux.trans_le h.small

lemma good_start (k : ℕ) : (start k).Good k 0 := by
  constructor <;> simp only [start]
  · have H : (64 + k - 1 : ℕ) + 1 = 64 + k := by omega
    nlinarith only [congrArg (fun x : ℕ => x * (64 + k + 1)) H]
  all_goals norm_num

lemma coeff (h : r.Good k i) (hd : 1 ≤ d ∧ d ≤ i+1) (hk : 3 ≤ k) :
    64*d ≤ r.q ∧ 3*r.q^2 ≤ r.slope k ∧ 128 ≤ r.slope k / (r.q*d) := by
  have hq : 64*d ≤ r.q := (Nat.mul_le_mul_left _ (hd.2.trans
    (Nat.le_self_pow (by decide : 3 ≠ 0) _))).trans h.scale
  have hc : 3*r.q^2 ≤ r.slope k := Nat.mul_le_mul hk
    ((Nat.pow_le_pow_left h.lo 2).trans (Nat.pow_le_pow_right (h.pos.trans_le h.lo) (by omega)))
  refine ⟨hq,hc,(Nat.le_div_iff_mul_le (Nat.mul_pos h.pos hd.1)).mpr ?_⟩
  nlinarith only [hc,Nat.mul_le_mul_left r.q hq,Nat.zero_le (r.q^2)]

structure Cost (r : Node) (k d : ℕ) : Prop where
  weight_ge : 2 ≤ r.weight k d
  below : (r.step k d).q*d < r.slope k
  above : r.slope k ≤ (r.step k d).q*d + 3*r.q*d
  fast : 64*r.q ≤ (r.step k d).q
  room : r.q^2 + (r.q+k)*d ≤ (r.step k d).q*d

lemma cost (h : r.Good k i) (hd : 1 ≤ d ∧ d ≤ i+1) (hk : 3 ≤ k) : r.Cost k d := by
  obtain ⟨hqd,hsl,hw⟩ := coeff h hd hk
  let w := r.weight k d
  have wh : w + 2 = r.slope k / (r.q*d) := by unfold w weight; omega
  have wge : 126 ≤ w := by omega
  have e : (r.step k d).q = w*r.q + r.v := rfl
  have hx := Nat.div_mul_le_self (r.slope k) (r.q*d)
  have hy : r.slope k < r.slope k / (r.q*d) * (r.q*d) + (r.q*d) :=
    Nat.lt_div_mul_add (Nat.mul_pos h.pos hd.1)
  rw [← wh] at hx hy
  have above : r.slope k ≤ (r.step k d).q*d + 3*r.q*d := by
    rw [e]
    nlinarith only [hy,Nat.zero_le (r.v*d)]
  refine ⟨by change 2 ≤ w; omega,?_,above,?_,?_⟩
  · rw [e]
    nlinarith only [hx,Nat.mul_le_mul_right d h.small,Nat.mul_pos h.pos hd.1]
  · rw [e]
    nlinarith only [Nat.mul_le_mul_right r.q wge,Nat.zero_le r.v,Nat.zero_le r.q]
  · nlinarith only [above,hsl,Nat.mul_le_mul_left r.q hqd,Nat.mul_le_mul_right d h.large,
                    Nat.zero_le (r.q*d)]

lemma next_eq (c : r.Cost k d) :
    (r.step k d).p = (r.step k d).u + r.p ∧
    (r.step k d).q = (r.step k d).v + r.q := by
  have hw : r.weight k d = r.weight k d - 1 + 1 := by have := c.weight_ge; omega
  constructor <;> simp only [step]
  · nlinarith only [congrArg (fun x => x*r.p) hw]
  · nlinarith only [congrArg (fun x => x*r.q) hw]

lemma lower_det (h : r.Good k i) (d : ℕ) :
    (r.step k d).p*r.q = r.p*(r.step k d).q + 1 := by
  simp only [step]
  nlinarith only [h.det]

lemma upper_det (h : r.Good k i) (d : ℕ) :
    (r.step k d).u*r.q = r.p*(r.step k d).v + 1 := by
  simp only [step]
  nlinarith only [h.det]

lemma good_step (h : r.Good k i) (c : r.Cost k d) : (r.step k d).Good k (i+1) := by
  have ea := next_eq c
  have uv : r.v ≤ r.u := by
    apply Nat.le_of_mul_le_mul_right _ h.pos
    nlinarith only [h.det,Nat.mul_le_mul_right r.v h.lo]
  constructor
  · have H := upper_det h d
    rw [ea.1,ea.2]
    nlinarith only [H]
  · simp only [step]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ h.lo) uv
  · simp only [step]
    exact h.aux.trans_le (Nat.le_add_left _ _)
  · omega
  · have hmul := Nat.pow_le_pow_left (show i+1+1 ≤ 2*(i+1) by omega) 3
    nlinarith only [c.fast,h.scale,hmul,Nat.zero_le r.q]
  · have := c.fast
    have := h.large
    omega

end Node
open Node

def state (k : ℕ) (d : ℕ → ℕ) : ℕ → Node
  | 0 => Node.start k
  | i+1 => (state k d i).step k (d i)

variable {k : ℕ} {d : ℕ → ℕ}

lemma state_good (hk : 3 ≤ k) (hd : admissible d) (i : ℕ) : (state k d i).Good k i := by
  induction i with
  | zero => exact good_start k
  | succ i ih => exact good_step ih (cost ih (hd i) hk)

lemma state_big (hk : 3 ≤ k) (hd : admissible d) (i : ℕ) : i+1 ≤ (state k d i).q := by
  have H := (state_good hk hd i).scale
  have h := Nat.le_self_pow (by decide : 3 ≠ 0) (i+1)
  omega

lemma strictly (hk : 3 ≤ k) (hd : admissible d) : StrictMono fun i => (state k d i).q := by
  apply strictMono_nat_of_lt_succ
  intro i
  have h := state_good hk hd i
  simp only [state]
  have := (cost h (hd i) hk).fast
  have := h.pos
  omega

end Erdos332.Power

import LawPlenty

/-! No panel of sufficiently large depth can beat the ceiling for
a different input. Forward translations can be chosen for each cell. -/
namespace Erdos332.Quota.Law
set_option autoImplicit false

def shift (a : Tape) (v : ℕ) : Tape := fun i => a (i+v)
def dry (a : Tape) (z k u : ℕ) : Prop :=
  ∀ x ≥ u, ∀ d ≥ z, d < z+k → bit a x + bit a (x+d) ≤ 1

variable {a : Tape} {B : Set ℕ} {u z k t : ℕ}

theorem dry_tail (ha : reads a B) (hz : 0 < z)
    (h : avoids B (Set.Ico z (z+k))) : ∃ C, dry a z k C := by
  obtain ⟨C,hC⟩ := cutoff h (z+k)
  refine ⟨C,?_⟩
  intro x hx d hd he
  unfold bit
  split
  next h1 =>
    split
    next h2 =>
      apply False.elim
      apply hC x ((ha _).mp h1) (x+d) ((ha _).mp h2) hx (by omega) (by omega) (by omega)
      exact ⟨by omega,by omega⟩
    omega
  split <;> omega

theorem dry_move (h : dry a z k u) {v : ℕ} (hv : u ≤ v) (r : ℕ) :
    dry (shift a r) z k v := by
  intro x hx d hd he
  have hh := h (x+r) (by omega) d hd he
  rw [show x+r+d = x+d+r by omega] at hh
  exact hh

theorem strip_bound (hz : 0 < z) (h : dry a z k u) (c : ℕ) :
    count a (strip z k u c) ≤ k := by
  induction k generalizing z u c with
  | zero => simp [strip,count]
  | succ k ih =>
    let s := sites z u (left c)
    have h1 : count a s ≤ 1 := by
      have hh := h (u + left (left c)) (by omega) z le_rfl (by omega)
      simpa only [s,sites,ite_eq_right (ne_of_gt hz),count,Nat.add_zero] using hh
    have hu := after_ge s u
    have h2 : dry a (z+1) k (after u s) :=
      fun x hx d hd he => h x (by omega) d (by omega) (by omega)
    have h3 := ih (by omega : 0 < z+1) h2 (right c)
    rw [strip,count_add]
    change count a s + count a (strip (z+1) k (after u s) (right c)) ≤ k+1
    omega

theorem block_bound (hz : 0 < z) (h : dry a z k u) (c : ℕ) :
    count a (block z k u c) ≤ k+2 := by
  let s := sites 0 u (left c)
  have he : count a s ≤ 2 := count_le a s
  have hu := after_ge s u
  have h2 : dry a z k (after u s) :=
    fun x hx d hd hf => h x (by omega) d hd hf
  have h3 := strip_bound hz h2 (right c)
  unfold block
  rw [count_add]
  change count a s + count a (strip z k (after u s) (right c)) ≤ k+2
  omega

theorem cell_bound (hz : 0 < z) (h : dry a z k u) (t c : ℕ) :
    count a (cell z k t u c) ≤ t*(k+2) := by
  induction t generalizing u c with
  | zero => simp [cell,count]
  | succ t ih =>
    let s := block z k u (left c)
    have he := block_bound hz h (left c)
    have hu := after_ge s u
    have h2 : dry a z k (after u s) :=
      fun x hx d hd hf => h x (by omega) d hd hf
    have h3 := ih h2 (right c)
    rw [cell,count_add,Nat.succ_mul,Nat.add_comm (t*(k+2))]
    exact Nat.add_le_add he h3

def beats (a : Tape) (p : ℕ) (s : Cell) :=
  (p+1)*s.length < 2*price p*count a s

def strong (a : Tape) (m : ℕ) (r : Panel) :=
  ∀ s ∈ r, ∃ v, beats (shift a v) (m+1) s

theorem ceiling (ha : reads a B) (hk : 0 < k) (h : ¬exactWidth B k) :
    ∃ C, ∀ t ≥ C, ∀ c, ∃ s ∈ bank t c, ∀ v, ¬beats (shift a v) (k+1) s := by
  rw [unsigned hk] at h
  push Not at h
  obtain ⟨z,hz,hh⟩ := h
  have hx : avoids B (Set.Ico z (z+k)) :=
    fun d hd hD => (not_lt_of_ge (hh d hD hd.1)) hd.2
  obtain ⟨C,hC⟩ := dry_tail ha hz hx
  refine ⟨C + Nat.pair (z-1) (k-1) + 1,?_⟩
  intro t ht c
  obtain ⟨u,hu,d,hd⟩ := bank_entry hz hk (by omega : Nat.pair (z-1) (k-1) < t) c
  refine ⟨_,hd,?_⟩
  intro v
  have h1 := cell_bound hz (dry_move hC (by omega : C ≤ u) v) t d
  unfold beats price
  rw [(cell_shape ..).2,max_eq_right (by omega : 1 ≤ k+1)]
  apply not_lt_of_ge
  apply le_trans (Nat.mul_le_mul_left (2*(k+1)) h1)
  exact le_of_eq (by ring)

end Erdos332.Quota.Law

import EraseChoose

/-! An input-independent schedule and a single sparse block at each stage. -/
namespace Erdos332.Quota.Erase
open Finset
open scoped Classical
set_option autoImplicit false

def request (t : ℕ) :=
  (Encodable.decode (Nat.unpair t).1 : Option (ℕ × Finset ℕ)).getD (0,∅)

def size (t : ℕ) := (request t).1 + 1
def mask (t : ℕ) := (request t).2

def prior : ℕ → ℕ
  | 0 => 0
  | t+1 => prior t + ((t+1)*(prior t+1))*size t

def lengthAt (t : ℕ) := ((t+1)*(prior t+1))*size t

theorem length_pos (t : ℕ) : 0 < lengthAt t :=
  Nat.mul_pos (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)) (Nat.succ_pos _)

theorem prior_succ (t : ℕ) : prior (t+1) = prior t + lengthAt t := rfl

theorem prior_strict : StrictMono prior :=
  strictMono_nat_of_lt_succ fun i => Nat.lt_add_of_pos_right (length_pos i)

theorem later {k : ℕ} (hk : 0 < k) (F : Finset ℕ) (u : ℕ) :
    ∃ t ≥ u, size t = k ∧ mask t = F := by
  let c := Encodable.encode (k-1,F)
  refine ⟨Nat.pair c u,Nat.right_le_pair _ _,?_⟩
  simp only [size,mask,request,Nat.unpair_pair,c,Encodable.encodek,Option.getD_some]
  exact ⟨by omega,trivial⟩

noncomputable def clock (i : ℕ) :=
  Nat.findGreatest (fun t => prior t ≤ i) i

theorem clock_bounds (i : ℕ) : prior (clock i) ≤ i ∧ i < prior (clock i+1) := by
  refine ⟨Nat.findGreatest_spec (P := fun t => prior t ≤ i)
    (Nat.zero_le _) (show prior 0 ≤ i from Nat.zero_le _),?_⟩
  by_contra hn
  have h := le_of_not_gt hn
  have hl := le_trans (prior_strict.id_le _) h
  exact Nat.not_succ_le_self (clock i) (Nat.le_findGreatest (P := fun t => prior t ≤ i) hl h)

theorem clock_eq {i t : ℕ} (h : prior t ≤ i) (h' : i < prior (t+1)) : clock i = t := by
  obtain ⟨h1,h2⟩ := clock_bounds i
  have := prior_strict.lt_iff_lt.mp (lt_of_le_of_lt h1 h')
  have := prior_strict.lt_iff_lt.mp (lt_of_le_of_lt h h2)
  omega

noncomputable def batch (A : Set ℕ) (t u : ℕ) :=
  best (eligible A u (t+1) (lengthAt t)) (press (size t) (mask t))

variable {A : Set ℕ} {t u : ℕ}

theorem batch_spec (ha : cofinal A) :
    eligible A u (t+1) (lengthAt t) (batch A t u) :=
  (best_spec (fallback ha u (t+1) (lengthAt t))).1

theorem batch_press (ha : cofinal A) (hv : available A (size t) (mask t)) :
    press (size t) (mask t) (batch A t u) :=
  (best_spec (fallback ha u (t+1) (lengthAt t))).2
    (repeated hv u (t+1) ((t+1)*(prior t+1)))

theorem batch_limit (ha : cofinal A) (t u : ℕ) :
    ∃ N, ∀ n ≥ N, batch (initial A n) t u = batch A t u :=
  best_limit ha u (t+1) (lengthAt t) (press (size t) (mask t))

end Erdos332.Quota.Erase

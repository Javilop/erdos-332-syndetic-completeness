import SignalScan
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Intervals

/-! Sliding count energies. No differences occur in the input statistic. -/
namespace Erdos332.Signal

open Finset
set_option autoImplicit false

def pulse (x h n : ℕ) : ℕ := if x ≤ n ∧ n < x+h then 1 else 0

def load (h n : ℕ) (xs : List ℕ) : ℕ := (xs.map (fun x => pulse x h n)).sum

def census (xs : List ℕ) (h : ℕ) : ℕ :=
  ∑ n ∈ range (xs.toFinset.sup id + h), (load h n xs)^2

def tent (h : ℕ) (ds : List ℕ) : ℕ := (ds.map (fun d => h-d)).sum

theorem overlap {x y h B : ℕ} (hxy : x ≤ y) (hb : x+h ≤ B) :
    ∑ n ∈ range B, pulse x h n * pulse y h n = h - (y-x) := by
  have he (n : ℕ) : pulse x h n * pulse y h n =
      if y ≤ n ∧ n < x+h then 1 else 0 := by
    unfold pulse
    split_ifs <;> first | rfl | omega
  have hr : (range B).filter (fun n => y ≤ n ∧ n < x+h) = Ico y (x+h) := by
    ext n
    simp only [mem_filter,mem_range,mem_Ico]
    omega
  simp_rw [he]
  rw [← sum_filter,hr,sum_const,Nat.card_Ico]
  simp only [nsmul_eq_mul,mul_one,Nat.cast_id]
  omega

theorem overlap_row {x h B L : ℕ} (xs : List ℕ) (hx : ∀ y ∈ xs, x < y)
    (hb : x+h ≤ B) (hl : h ≤ L+1) :
    ∑ n ∈ range B, pulse x h n * load h n xs = tent h (row L x xs) := by
  induction xs with
  | nil => simp [load,tent,row]
  | cons y ys ih =>
    have hxy := hx y (by simp)
    have hi := ih fun t ht => hx t (by simp [ht])
    have hh (n : ℕ) : load h n (y::ys) = pulse y h n + load h n ys := by simp [load]
    simp_rw [hh,mul_add]
    rw [sum_add_distrib,overlap hxy.le hb,hi,row]
    split
    · simp [tent]
    · rw [show h-(y-x)=0 by omega,zero_add]

theorem census_aux {h B L : ℕ} {xs : List ℕ} (hs : xs.Pairwise (· < ·))
    (hb : ∀ x ∈ xs, x+h ≤ B) (hl : h ≤ L+1) :
    ∑ n ∈ range B, (load h n xs)^2 = h*xs.length + 2*tent h (scan L xs) := by
  induction xs with
  | nil => simp [load,scan,tent]
  | cons x xs ih =>
    obtain ⟨hx,hs'⟩ := List.pairwise_cons.mp hs
    have hh := hb x (by simp)
    have hi := ih hs' fun t ht => hb t (by simp [ht])
    have ee (n : ℕ) : (load h n (x::xs))^2 = pulse x h n * pulse x h n +
        2*(pulse x h n * load h n xs) + (load h n xs)^2 := by
      simp only [load,List.map_cons,List.sum_cons]
      ring
    simp_rw [ee]
    rw [sum_add_distrib,sum_add_distrib,← mul_sum,overlap le_rfl hh,
      overlap_row xs hx hh hl,hi,List.length_cons,scan]
    have ha (a b : List ℕ) : tent h (a++b) = tent h a + tent h b := by simp [tent]
    rw [ha,Nat.sub_self,Nat.sub_zero]
    ring

theorem census_eq {xs : List ℕ} (hs : xs.Pairwise (· < ·)) {L h : ℕ} (hl : h ≤ L+1) :
    census xs h = h*xs.length + 2*tent h (scan L xs) := by
  apply census_aux hs _ hl
  intro x hx
  have h : id x ≤ xs.toFinset.sup id := le_sup (List.mem_toFinset.mpr hx)
  exact Nat.add_le_add_right h _

theorem scan_cap (L : ℕ) (xs : List ℕ) : ∀ d ∈ scan L xs, d ≤ L := by
  have hr (x : ℕ) (ys : List ℕ) : ∀ d ∈ row L x ys, d ≤ L := by
    induction ys with
    | nil => simp [row]
    | cons y ys ih =>
      rw [row]
      split
      · intro d hd
        rcases List.mem_cons.mp hd with e|hh
        · omega
        · exact ih d hh
      · exact ih
  induction xs with
  | nil => simp [scan]
  | cons x xs ih =>
    intro d hd
    rw [scan,List.mem_append] at hd
    exact hd.elim (hr x xs d) (ih d)

end Erdos332.Signal

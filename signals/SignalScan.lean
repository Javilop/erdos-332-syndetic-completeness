import Criterion
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A finite statistic of an unweighted list. The cutoff is the sample size. -/
namespace Erdos332.Signal

set_option autoImplicit false

def row (L x : ℕ) : List ℕ → List ℕ
  | [] => []
  | y :: ys => if y - x ≤ L then (y-x) :: row L x ys else row L x ys

def scan (L : ℕ) : List ℕ → List ℕ
  | [] => []
  | x :: xs => row L x xs ++ scan L xs

def mass (xs : List ℕ) : ℕ := xs.sum

def energy (xs : List ℕ) : ℕ := (xs.map (fun d => d^2)).sum

def passes (M j : ℕ) (xs : List ℕ) : Prop :=
  let L := xs.length
  let ds := scan L xs
  2 * ds.length ≤ L ∧ 4 * mass ds = j*L ∧ 8 * energy ds ≤ (j^2 + M^2)*L

def admits (A : Set ℕ) (M : ℕ) : Prop :=
  ∀ j N : ℕ, ∃ xs : List ℕ, xs.Pairwise (· < ·) ∧ (∀ x ∈ xs, x ∈ A) ∧
    N < xs.length ∧ passes M j xs

def width (A : Set ℕ) (M : ℕ) : Prop :=
  ∀ z : ℤ, ∃ s ∈ D_A A, z ≤ s ∧ s < z + (M:ℤ)

theorem row_nil {L x : ℕ} {xs : List ℕ} (h : ∀ y ∈ xs, x+L < y) : row L x xs = [] := by
  induction xs with
  | nil => rfl
  | cons y ys ih =>
    have hy := h y (by simp)
    rw [row, ite_eq_right (by omega)]
    exact ih fun t ht => h t (by simp [ht])

theorem row_mem {L x d : ℕ} {xs : List ℕ} (h : d ∈ row L x xs) :
    ∃ y ∈ xs, d = y-x := by
  induction xs with
  | nil => simp [row] at h
  | cons y ys ih =>
    rw [row] at h
    split at h
    · rcases List.mem_cons.mp h with e|ht
      · exact ⟨y,by simp,e⟩
      obtain ⟨t,ht',e⟩ := ih ht
      exact ⟨t,by simp [ht'],e⟩
    · obtain ⟨t,ht,e⟩ := ih h
      exact ⟨t,by simp [ht],e⟩

theorem row_len {L x : ℕ} {xs : List ℕ} : (row L x xs).length ≤ xs.length := by
  induction xs with
  | nil => simp [row]
  | cons y ys ih =>
    rw [row]
    split <;> simp only [List.length_cons] <;> omega

theorem row_unique {L x : ℕ} {xs : List ℕ} (hs : xs.Pairwise (· < ·))
    (h : ∀ y ∈ xs, x < y) : (row L x xs).Nodup := by
  induction xs with
  | nil => simp [row]
  | cons y ys ih =>
    obtain ⟨hy,hys⟩ := List.pairwise_cons.mp hs
    have hn := ih hys fun t ht => h t (by simp [ht])
    rw [row]
    split
    · refine List.nodup_cons.mpr ⟨?_,hn⟩
      intro hm
      obtain ⟨t,ht,he⟩ := row_mem hm
      have := hy t ht
      have := h y (by simp)
      omega
    · exact hn

end Erdos332.Signal

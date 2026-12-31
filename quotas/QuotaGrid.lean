import QuotaTheorem

/-! A preassigned clock making a complete subfamily of ordinary majority tests. -/
namespace Erdos332.Quota
open Finset
open scoped Classical
set_option autoImplicit false

def start : ℕ → ℕ
  | 0 => 0
  | t+1 => start t + (t+1)*(start t+1)

theorem start_strict : StrictMono start := by
  apply strictMono_nat_of_lt_succ
  intro t
  rw [start]
  exact Nat.lt_add_of_pos_right (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _))

noncomputable def tick (j : ℕ) := Nat.findGreatest (fun t => start t ≤ j) j

theorem tick_block {j t : ℕ} (h : start t ≤ j) (h' : j < start (t+1)) :
    tick j = t := by
  have ht := Nat.le_findGreatest (P := fun i => start i ≤ j)
    (le_trans (show t ≤ start t from start_strict.id_le t) h) h
  have hl : start (tick j) ≤ j := Nat.findGreatest_spec
    (P := fun i => start i ≤ j) (le_trans (show t ≤ start t from start_strict.id_le t) h) h
  exact le_antisymm (Nat.le_of_lt_succ (start_strict.lt_iff_lt.mp (lt_of_le_of_lt hl h'))) ht

def label (t : ℕ) := (Nat.unpair t).1 + 1

def grid (e : ℕ → ℕ) (m : ℕ) : Prop :=
  ∀ t j, start t ≤ j → j < start (t+1) →
    e (2*j+1) - e (2*j) ∈ Set.Ico (label t) (label t+m)

variable {e : ℕ → ℕ} {m : ℕ} {A : Set ℕ}

theorem pairs_of_width (h : exactWidth A m) (z : ℕ) (hz : 0 < z) (u : ℕ) :
    ∃ w : ℕ × ℕ, u ≤ w.1 ∧ w.1 < w.2 ∧ w.1 ∈ A ∧ w.2 ∈ A ∧
      w.2-w.1 ∈ Set.Ico z (z+m) := by
  obtain ⟨d,hd,hl,hr⟩ := h (z : ℤ)
  obtain ⟨x,y,hx,hy,_,huy,hxy⟩ := (mem_iff _ _).mp hd u
  exact ⟨(y,x),huy,by dsimp; omega,hy,hx,by show z ≤ x-y ∧ x-y < z+m; omega⟩

theorem threading (w : ℕ → ℕ × ℕ) (h : ∀ i, (w i).1 < (w i).2)
    (hh : ∀ i, (w i).2 < (w (i+1)).1) :
    ∃ e : ℕ → ℕ, StrictMono e ∧ ∀ i, e (2*i) = (w i).1 ∧ e (2*i+1) = (w i).2 := by
  let f (n : ℕ) := if n%2 = 0 then (w (n/2)).1 else (w (n/2)).2
  have hf (i : ℕ) : f (2*i) = (w i).1 ∧ f (2*i+1) = (w i).2 := by
    unfold f
    rw [ite_eq_left (show (2*i)%2 = 0 by omega),ite_eq_right (show (2*i+1)%2 ≠ 0 by omega),
      show 2*i/2 = i by omega,show (2*i+1)/2 = i by omega]
    trivial
  refine ⟨f,strictMono_nat_of_lt_succ (fun i => ?_),hf⟩
  let j := i/2
  have hj : i = 2*j ∨ i = 2*j+1 := by unfold j; omega
  rcases hj with hj|hj
  · rw [hj,(hf j).1,(hf j).2]
    exact h _
  rw [hj,(hf j).2,show 2*j+1+1 = 2*(j+1) by omega,(hf (j+1)).1]
  exact hh _

theorem grid_exists (h : exactWidth A m) :
    ∃ e : ℕ → ℕ, StrictMono e ∧ Set.range e ⊆ A ∧ grid e m := by
  choose pick hp using fun (i u : ℕ) =>
    pairs_of_width h (label (tick i)) (Nat.succ_pos _) u
  let w : ℕ → ℕ × ℕ := Nat.rec (pick 0 0) (fun j p => pick (j+1) (p.2+1))
  let u : ℕ → ℕ := Nat.rec 0 (fun j _ => (w j).2+1)
  have he (j : ℕ) : w j = pick j (u j) := by cases j <;> rfl
  have hx (j : ℕ) : u j ≤ (w j).1 ∧ (w j).1 < (w j).2 ∧ (w j).1 ∈ A ∧
      (w j).2 ∈ A ∧ (w j).2 - (w j).1 ∈ Set.Ico (label (tick j)) (label (tick j)+m) := by
    rw [he j]
    exact hp _ _
  obtain ⟨f,hf,hw⟩ := threading w (fun i => (hx i).2.1) (fun i => (hx (i+1)).1)
  refine ⟨f,hf,?_,?_⟩
  · rintro _ ⟨n,rfl⟩
    let j := n/2
    have hj : n = 2*j ∨ n = 2*j+1 := by unfold j; omega
    rcases hj with hj|hj
    · rw [hj,(hw j).1]
      exact (hx j).2.2.1
    rw [hj,(hw j).2]
    exact (hx j).2.2.2.1
  intro t j hlo hhi
  rw [(hw j).1,(hw j).2,← tick_block hlo hhi]
  exact (hx j).2.2.2.2

end Erdos332.Quota

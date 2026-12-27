import Excursions332
import Results

/-! A synchronized test for a sequence of sets. At round n take n+1
disjoint pairs of one common width, one in each of the first n+1 sets.
Even the gaps left unused can be prescribed arbitrarily large. -/
namespace Erdos332.Sync
open Set Staircase
open scoped Classical
set_option autoImplicit false

def Walk (w : ℕ → ℕ) (C : ℕ) : Prop :=
  (∀ i, 0 < w i) ∧ (∀ i, w (i+1) ≤ w i + C ∧ w i ≤ w (i+1) + C) ∧
  (∀ N, ∃ i ≥ N, w i ≤ C) ∧ (∀ B, ∃ i, B < w i)

def Positions (A : ℕ → Set ℕ) (w g : ℕ → ℕ) (x : ℕ → ℕ → ℕ) : Prop :=
  (∀ n i, i ≤ n → n ≤ x n i ∧ x n i ∈ A i ∧ x n i + w n ∈ A i) ∧
  (∀ n i, i < n → x n i + w n + g n < x n (i+1)) ∧
  (∀ n, x n n + w n + g n < x (n+1) 0)

def Test (A : ℕ → Set ℕ) (C : ℕ) (g : ℕ → ℕ) : Prop :=
  ∃ (w : ℕ → ℕ) (x : ℕ → ℕ → ℕ), Walk w C ∧ Positions A w g x

def Common (A : ℕ → Set ℕ) (C : ℕ) : Prop :=
  0 < C ∧ ∀ z : ℤ, ∃ d ∈ (⋂ i, D_A (A i)), z ≤ d ∧ d < z + (C:ℤ)

def repeats (w : ℕ → ℕ) (d : ℕ) := ∀ N, ∃ i ≥ N, w i = d

variable {A : ℕ → Set ℕ} {C : ℕ} {w g : ℕ → ℕ} {x : ℕ → ℕ → ℕ}

lemma crossing (h : Walk w C) (b : ℕ) :
    ∃ d, repeats w d ∧ b < d ∧ d ≤ b+C := by
  obtain ⟨_,hs,hr,hu⟩ := h
  have hits (N : ℕ) : ∃ i ≥ N, b < w i ∧ w i ≤ b+C := by
    obtain ⟨i,hi,hl⟩ := hr N
    by_contra ht
    have low (j : ℕ) (hj : i ≤ j) : w j ≤ b := by
      induction j, hj using Nat.le_induction with
      | base => exact le_of_not_gt fun h' => ht ⟨i,hi,h',by omega⟩
      | succ j hj ih =>
        exact le_of_not_gt fun h' => ht ⟨j+1,by omega,h',by have := (hs j).1; omega⟩
    obtain ⟨M,hM⟩ := ((finite_Iic i).image w).bddAbove
    obtain ⟨j,hj⟩ := hu (M+b)
    rcases le_total j i with le|le
    · have : w j ≤ M := hM ⟨j,le,rfl⟩
      omega
    · have := low j le
      omega
  by_contra hn
  have small : ∀ d ∈ Ioc b (b+C), ∃ N, ∀ i ≥ N, w i ≠ d := by
    intro d hd
    by_contra! h
    exact hn ⟨d,h,hd⟩
  choose! N hN using small
  obtain ⟨M,hM⟩ := ((finite_Ioc b (b+C)).image N).bddAbove
  obtain ⟨i,hi,h₁,h₂⟩ := hits M
  have e : w i ∈ Ioc b (b+C) := ⟨h₁,h₂⟩
  exact hN _ e i ((hM ⟨_,e,rfl⟩).trans hi) rfl

lemma recurring (h : Positions A w g x) {d : ℕ} (hd : repeats w d) :
    ↑d ∈ (⋂ i, D_A (A i)) ∧ -(d:ℤ) ∈ (⋂ i, D_A (A i)) := by
  have hh (i N : ℕ) : ∃ u ≥ N, u ∈ A i ∧ u+d ∈ A i := by
    obtain ⟨n,hn,he⟩ := hd (i+N)
    obtain ⟨l,a,b⟩ := h.1 n i (by omega)
    rw [he] at b
    exact ⟨x n i,by omega,a,b⟩
  constructor
  · apply mem_iInter.mpr
    intro i
    apply (mem_iff _ _).mpr
    intro N
    obtain ⟨u,hu,ha,hb⟩ := hh i N
    exact ⟨_,_,hb,ha,by omega,hu,by omega⟩
  · apply mem_iInter.mpr
    intro i
    apply (mem_iff _ _).mpr
    intro N
    obtain ⟨u,hu,ha,hb⟩ := hh i N
    exact ⟨_,_,ha,hb,hu,by omega,by omega⟩

theorem sufficient (h : Test A C g) : Common A C := by
  obtain ⟨w,x,hw,hx⟩ := h
  obtain ⟨d,hd,h₀,h₁⟩ := crossing hw 0
  refine ⟨by omega,fun z => ?_⟩
  by_cases hz : 0 < z
  · obtain ⟨j,hj,h₂,h₃⟩ := crossing hw (z-1).toNat
    exact ⟨_,(recurring hx hj).1,by omega,by omega⟩
  by_cases hu : z+C ≤ 0
  · obtain ⟨j,hj,h₂,h₃⟩ := crossing hw (-z-C).toNat
    exact ⟨_,(recurring hx hj).2,by omega,by omega⟩
  exact ⟨0,mem_iInter.mpr fun i => zero_mem (mem_iInter.mp (recurring hx hd).1 i),by omega,by omega⟩

lemma walk_of_common (h : Common A C) :
    ∃ w, Walk w C ∧ ∀ i, (w i:ℤ) ∈ (⋂ j, D_A (A j)) := by
  have step (b : ℕ) : ∃ v : ℕ, (v:ℤ) ∈ (⋂ j, D_A (A j)) ∧ b < v ∧ v ≤ b+C := by
    obtain ⟨z,hz,h₁,h₂⟩ := h.2 (b+1)
    exact ⟨z.toNat,by rw [Int.toNat_of_nonneg (by omega)]; exact hz,by omega,by omega⟩
  choose f hf using step
  let v (i : ℕ) := f^[i+1] 0
  have v0 : v 0 ≤ C := by simpa [v] using (hf 0).2.2
  have next (i : ℕ) : v i < v (i+1) ∧ v (i+1) ≤ v i + C := by
    unfold v
    rw [Function.iterate_succ_apply' f (i+1)]
    exact (hf _).2
  have mono := strictMono_nat_of_lt_succ (fun i => (next i).1)
  have vw (i : ℕ) : (v i:ℤ) ∈ (⋂ j, D_A (A j)) ∧ 0 < v i := by
    unfold v
    rw [Function.iterate_succ_apply']
    exact ⟨(hf _).1,lt_of_le_of_lt (Nat.zero_le _) (hf _).2.1⟩
  refine ⟨fun i => v (tent i),⟨fun i => (vw _).2,?_,?_,?_⟩,fun i => (vw _).1⟩
  · intro i
    obtain ⟨l,u⟩ := tent_step i
    exact ⟨(mono.monotone u).trans (next _).2,(mono.monotone l).trans (next _).2⟩
  · intro N
    exact ⟨N*N,Nat.le_mul_self N,by dsimp only; rw [tent_zero]; exact v0⟩
  · intro B
    refine ⟨(B+1)*(B+1)+(B+1),?_⟩
    dsimp only
    rw [tent_peak]
    exact mono.id_le (B+1)

lemma locations (h : ∀ i, (w i:ℤ) ∈ (⋂ j, D_A (A j))) (g : ℕ → ℕ) :
    ∃ x, Positions A w g x := by
  have step (n i B : ℕ) : ∃ a : ℕ, n ≤ a ∧ B ≤ a ∧ a ∈ A i ∧ a+w n ∈ A i := by
    obtain ⟨y,a,hy,ha,_,hl,e⟩ := (mem_iff _ _).mp (mem_iInter.mp (h n) i) (n+B)
    exact ⟨a,by omega,by omega,ha,by rw [show a+w n=y by omega]; exact hy⟩
  choose f hf using step
  let block (n B : ℕ) : ℕ → ℕ :=
    Nat.rec (f n 0 B) fun i a => f n (i+1) (a+w n+g n+1)
  let start : ℕ → ℕ := Nat.rec 0 fun n B => block n B n + w n + g n + 1
  refine ⟨fun n i => block n (start n) i,?_,?_,?_⟩
  · intro n i _
    cases i with
    | zero => exact ⟨(hf _ _ _).1,(hf _ _ _).2.2⟩
    | succ i => exact ⟨(hf _ _ _).1,(hf _ _ _).2.2⟩
  · intro n i _
    exact (hf n (i+1) (block n (start n) i + w n + g n + 1)).2.1
  · intro n
    exact (hf (n+1) 0 (start (n+1))).2.1

theorem synchronized_iff (A : ℕ → Set ℕ) (C : ℕ) (g : ℕ → ℕ) :
    Test A C g ↔ Common A C := by
  refine ⟨sufficient,fun h => ?_⟩
  obtain ⟨w,hw,h⟩ := walk_of_common h
  obtain ⟨x,hx⟩ := locations h g
  exact ⟨w,x,hw,hx⟩

theorem erdos_332_countable (A : ℕ → Set ℕ) (g : ℕ → ℕ) :
    (∃ C, Test A C g) ↔ HasBoundedGaps (⋂ i, D_A (A i)) :=
  exists_congr fun C => synchronized_iff A C g

end Erdos332.Sync

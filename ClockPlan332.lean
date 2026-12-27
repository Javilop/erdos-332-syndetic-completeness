import ClockBlock332

/-! # Joining independent blocks

Each interval [p j,p (j+1)) contains a first one at x j. The second one is
at y j on selected blocks and at z j elsewhere. Every sufficiently large
distance occurs as y j - x j arbitrarily late. The delayed gap and all
interblock gaps tend to infinity. The empty selection is the reference run.
-/

noncomputable section
namespace Erdos332.Clock
open Set
open scoped Classical
set_option autoImplicit false

def Often (F : ℕ → Prop) : Prop := ∀ N, ∃ n ≥ N, F n

structure Plan where
  p : ℕ → ℕ
  x : ℕ → ℕ
  y : ℕ → ℕ
  z : ℕ → ℕ
  start : p 0 = 0
  room : ∀ i, p i + i ≤ x i
  rise : ∀ i, x i < y i
  delay : ∀ i, y i + i ≤ z i
  last : ∀ i, z i < p (i+1)
  widths : ∃ R, ∀ d ≥ R, Often (fun j => y j = x j + d)

variable {S : Type} (T : Step S) (P : Tests S)

def Sync (L : Plan) : Prop :=
  ∀ j s, let short := double (L.x j) (L.y j)
         let long := double (L.x j) (L.z j)
         read T short (L.p j) (L.p (j+1)) s = read T long (L.p j) (L.p (j+1)) s ∧
         ∀ e < j, hit T P short (L.p j) (L.p (j+1)) s e →
                  hit T P long (L.p j) (L.p (j+1)) s e

theorem plan_exists [Fintype S] (H : ℕ → ℕ) :
    ∃ L : Plan, Sync T P L ∧ ∀ j, H j ≤ L.x j := by
  obtain ⟨R,hR⟩ := move_exists T P
  let c (j : ℕ) := R+1+(Nat.unpair j).1
  let make (j p : ℕ) : Block T P (j+H j) (c j) p :=
    Classical.choice (hR _ _ _ (by unfold c; omega))
  let p : ℕ → ℕ := Nat.rec 0 (fun j a => (make j a).b)
  let B (j : ℕ) := make j (p j)
  have widths : ∃ R, ∀ d ≥ R, Often (fun j => (B j).y = (B j).x + d) := by
    refine ⟨R+1,fun d hd N => ?_⟩
    let j := Nat.pair (d-(R+1)) N
    have hc : c j = d := by simp [c,j,Nat.add_sub_of_le hd]
    exact ⟨j,Nat.right_le_pair _ _,(B j).short.trans (congrArg ((B j).x + ·) hc)⟩
  let L : Plan :=
    ⟨p,fun j => (B j).x,fun j => (B j).y,fun j => (B j).z,rfl,
     fun j => by have := (B j).room; omega,fun j => (B j).rise,
     fun j => by have := (B j).delay; omega,fun j => (B j).last,widths⟩
  refine ⟨L,fun j s => ?_,fun j => ?_⟩
  · exact ⟨(B j).exit s,fun e he => (B j).keep s e (by omega)⟩
  · exact (Nat.le_add_left _ _).trans ((Nat.le_add_left _ _).trans (B j).room)

namespace Plan
variable (L : Plan) (U : Set ℕ)

def second (j : ℕ) := if j ∈ U then L.y j else L.z j
def pair (j : ℕ) := double (L.x j) (L.second U j)
def word : Tape := fun n => decide (∃ j, n = L.x j ∨ n = L.second U j)

theorem second_bounds (j : ℕ) :
    L.x j < L.second U j ∧ L.second U j ≤ L.z j := by
  have := L.rise j
  have := L.delay j
  unfold second
  split <;> omega

theorem strict : StrictMono L.p := by
  apply strictMono_nat_of_lt_succ
  intro j
  have := L.room j
  have := L.rise j
  have := L.delay j
  have := L.last j
  omega

theorem lower (j : ℕ) : j ≤ L.p j := L.strict.id_le j

theorem bounds {j n : ℕ} (h : n = L.x j ∨ n = L.second U j) :
    L.p j + j ≤ n ∧ n < L.p (j+1) := by
  have := L.second_bounds U j
  have := L.room j
  have := L.last j
  omega

theorem index_unique {j k n : ℕ} (ha : L.p j ≤ n) (hb : n < L.p (j+1))
    (hc : L.p k ≤ n) (hd : n < L.p (k+1)) : j = k := by
  rcases lt_trichotomy j k with h|h|h
  · have := L.strict.monotone (show j+1 ≤ k from h)
    omega
  · exact h
  · have := L.strict.monotone (show k+1 ≤ j from h)
    omega

theorem index_exists (n : ℕ) : ∃ j, L.p j ≤ n ∧ n < L.p (j+1) := by
  have ex : ∃ j, n < L.p (j+1) := ⟨n,L.lower (n+1)⟩
  refine ⟨Nat.find ex,?_,Nat.find_spec ex⟩
  by_cases hh : Nat.find ex = 0
  · rw [hh,L.start]
    omega
  obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero hh
  have : ¬ n < L.p (j+1) := Nat.find_min ex (show j < Nat.find ex by omega)
  rw [hj]
  exact le_of_not_gt this

theorem mem (n : ℕ) :
    n ∈ ones (L.word U) ↔ ∃ j, n = L.x j ∨ n = L.second U j := by simp [word,ones]

theorem local_word (j : ℕ) : ∀ n, L.p j ≤ n → n < L.p (j+1) →
    L.word U n = L.pair U j n := by
  intro n ha hb
  apply Bool.eq_iff_iff.mpr
  change n ∈ ones (L.word U) ↔ _
  rw [mem]
  simp only [pair,double,decide_eq_true_eq]
  constructor
  · rintro ⟨k,hk⟩
    obtain ⟨hc,hd⟩ := L.bounds U hk
    rwa [L.index_unique ha hb (by omega : L.p k ≤ n) hd]
  · exact fun h => ⟨j,h⟩

end Plan

end Erdos332.Clock

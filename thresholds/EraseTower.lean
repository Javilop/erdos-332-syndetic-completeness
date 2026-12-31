import ErasePaint

/-! A single thick set of distances with finite restrictions controlled at bounded cost. -/
namespace Erdos332.Quota.Erase
open Finset
open scoped Classical
set_option autoImplicit false

def height (B : ℕ → Band) : ℕ → ℕ
  | 0 => 0
  | n+1 => (B n).H

def tower (T : Set ℕ) (C : ℕ) (B : ℕ → Band) : Prop :=
  ∀ n, (B n).W = height B n + n+1 ∧ (B n).P = C*2^(n+1) ∧ (B n).broad T

def bandSet (B : ℕ → Band) (n : ℕ) : Set ℕ :=
  {d | (B n).D ≤ d + (n+1) ∧ d ≤ (B n).D + (n+1)}

def stage (B : ℕ → Band) (n : ℕ) : Set ℕ :=
  {d | ∃ i < n, d ∈ bandSet B i}

def thin (B : ℕ → Band) : Set ℕ := {d | ∃ i, d ∈ bandSet B i}

variable {T : Set ℕ} {C n d : ℕ} {B : ℕ → Band}

theorem tower_exists (ht : thick T) (hc : 0 < C) : ∃ B, tower T C B := by
  choose pick hp using fun n h : ℕ => Band.make ht
    (Nat.succ_pos (h+n)) (Nat.mul_pos hc (show 0 < 2^(n+1) from Nat.pow_pos (by decide)))
  let B : ℕ → Band := Nat.rec (pick 0 0) (fun n b => pick (n+1) b.H)
  have he (n : ℕ) : B n = pick n (height B n) := by cases n <;> rfl
  refine ⟨B,fun n => ?_⟩
  rw [he n]
  exact hp _ _

theorem limits (hb : tower T C B) (hd : d ∈ bandSet B n) :
    n+1 ≤ d ∧ (B n).near d ∧ d ≤ (B n).H ∧ d ∈ T := by
  obtain ⟨hw,_,hbr⟩ := hb n
  have hw' := (B n).wl
  have hd' := (B n).dl
  change (B n).D ≤ d + (n+1) ∧ d ≤ (B n).D + (n+1) at hd
  have h : d ≤ (B n).H := by unfold Band.H; omega
  exact ⟨by omega,by unfold Band.near; omega,h,hbr _ (by omega) h⟩

theorem stage_bound (hb : tower T C B) (n : ℕ) : ∀ d ∈ stage B n, d ≤ height B n := by
  induction n with
  | zero => rintro d ⟨i,hi,_⟩; omega
  | succ n ih =>
    rintro d ⟨i,hi,h⟩
    rw [height]
    by_cases he : i = n
    · subst i; exact (limits hb h).2.2.1
    have := ih d ⟨i,by omega,h⟩
    have := (hb n).1
    have := (B n).wh
    omega

theorem thin_positive (hb : tower T C B) : positive (thin B) := by
  rintro d ⟨i,h⟩
  exact lt_of_lt_of_le (Nat.succ_pos _) (limits hb h).1

theorem thin_thick (B : ℕ → Band) : thick (thin B) := by
  intro m hm
  have := (B m).lp
  have := (B m).dl
  refine ⟨(B m).D,by omega,fun d h1 h2 => ⟨m,?_⟩⟩
  exact ⟨by omega,by omega⟩

theorem thin_subset (hb : tower T C B) : thin B ⊆ T := by
  rintro d ⟨i,hi⟩
  exact (limits hb hi).2.2.2

theorem captured (hb : tower T C B) (hd : d ∈ thin B) (hl : d ≤ n) : d ∈ stage B n := by
  obtain ⟨i,hi⟩ := hd
  have := (limits hb hi).1
  exact ⟨i,by omega,hi⟩

end Erdos332.Quota.Erase

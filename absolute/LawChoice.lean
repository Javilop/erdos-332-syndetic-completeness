import LawBlind

/-! Even an arbitrary choice from a countable menu of fixed sound
observers misses some sparse positive input. -/
namespace Erdos332.Quota.Law
set_option autoImplicit false

abbrev Library := ℕ → ℕ → Panel

def valid (E : Library) : Prop :=
  ∀ i B, majorityAt (E i) (tape B) → HasBoundedGaps (D_A B)

def frozen (E : Library) : Rule :=
  fun p n A => wins (tape A) (right p+1) (E (left p) n)

theorem subcount {A B : Set ℕ} (h : A ⊆ B) (s : Cell) :
    count (tape A) s ≤ count (tape B) s := by
  induction s with
  | nil => exact le_rfl
  | cons i l ih =>
    rw [count,count]
    apply Nat.add_le_add _ ih
    unfold bit
    split
    next hx => rw [ite_eq_left ((tape_reads B i).mpr (h ((tape_reads A i).mp hx)))]
    exact Nat.zero_le _

theorem frozen_up (E : Library) : upward (frozen E) := by
  intro p n A B h ha s hs
  exact le_trans (ha s hs) (Nat.mul_le_mul_left _ (subcount h _))

theorem frozen_local (E : Library) : localRule (frozen E) := by
  intro p n
  let r := E (left p) n
  refine ⟨after 0 r.flatten,?_⟩
  intro A B he
  have hh : test (tape A) (right p+1) r = test (tape B) (right p+1) r := by
    apply test_same
    intro i hi
    apply Bool.eq_iff_iff.mpr
    rw [tape_reads,tape_reads]
    exact he _ (after_gt hi _)
  unfold frozen
  rw [← test_iff,← test_iff]
  exact congrArg (· = true) hh |>.to_iff

theorem frozen_safe {E : Library} (hv : valid E) : reliable (frozen E) :=
  fun p A h => hv (left p) A ⟨right p+1,Nat.succ_pos _,h⟩

theorem menu_fails {E : Library} (hv : valid E) (g : ℕ → ℕ) :
    ∃ A : Set ℕ, D_A A = Set.univ ∧ erdos_332.answer A ∧
      (∀ i, ¬majorityAt (E i) (tape A)) ∧
      ∃ (X : ℕ → Seed) (x : ℕ → ℕ), A = ladder X ∧ stepper X x ∧
        ∀ j, j+g j ≤ x j := by
  obtain ⟨A,hA,hN,hx⟩ := no_fixed (frozen_up E) (frozen_local E) (frozen_safe hv) g
  refine ⟨A,hA,(direct _).mpr ?_,?_,hx⟩
  · rw [hA]
    exact ⟨1,by decide,fun z => ⟨z,Set.mem_univ _,le_rfl,by omega⟩⟩
  rintro i ⟨p,hp,h⟩
  obtain ⟨N,hN⟩ := hN (Nat.pair i (p-1))
  obtain ⟨n,hn,hw⟩ := h N
  apply hN n hn
  unfold frozen
  rw [(digits ..).1,(digits ..).2,Nat.sub_add_cancel hp]
  exact hw

theorem no_prefixed_bits (b : ℕ → Tape) :
    ∃ A : Set ℕ, D_A A = Set.univ ∧ scores (board (tape A)) (tape A) 1 ∧
      ∀ i, ¬majorityAt (output (b i)) (tape A) := by
  obtain ⟨A,hA,_,hn,_⟩ := menu_fails (E := fun i => output (b i))
    (fun i => transferred (b i)) (fun _ => 0)
  refine ⟨A,hA,(sharp (tape_reads _) (by decide : 0 < 1)).1.mpr ?_,hn⟩
  intro z
  rw [hA]
  exact ⟨z,Set.mem_univ _,le_rfl,by omega⟩

end Erdos332.Quota.Law

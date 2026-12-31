import HallCells

/-! Every list has an avoiding witness below the sharp threshold. -/
namespace Erdos332.Quota.Hall
open Finset Erase
open scoped Classical
set_option autoImplicit false

variable {A U : Set ℕ} {a b c p q n r u : ℕ} {e : ℕ → ℕ} {Z : Finset ℕ}

theorem clear_tail (hn : ¬small A U a b) (ha : 0 < a) (r : ℕ) :
    ∃ u, ∀ X, late A u X → ∃ Y ⊆ X, clear U r Y ∧
      (4*a-1)*X.card ≤ 4*b*Y.card := by
  let B : Band := ⟨r+1,4*a,2,Nat.succ_pos _,by omega,le_rfl⟩
  obtain ⟨u,hu⟩ := uniform_tail hn B.L
  refine ⟨u,fun X hx => ?_⟩
  obtain ⟨t,_,ht⟩ := cheap_cut B X
  let S := X.filter (fun x => ¬B.cut t x)
  obtain ⟨Y,hy,hi,hb⟩ := cells (X := S) (a := a) (b := b) (U := U)
    B t (fun _ h => (mem_filter.mp h).2)
    (fun W hw => hu W (fun x h => hx x (mem_filter.mp (hw h)).1))
  refine ⟨Y,Subset.trans hy (filter_subset _ _),
    fun x h1 y h2 he hd => hi x h1 y h2 he (Nat.le_succ_of_le hd),?_⟩
  have hc : (X.filter (B.cut t)).card + S.card = X.card :=
    @card_filter_add_card_filter_not ℕ X (B.cut t) _ _
  change 4*a*(X.filter (B.cut t)).card ≤ X.card at ht
  have h1 := congrArg (4*a * ·) hc
  rw [Nat.mul_add] at h1
  rw [Nat.sub_mul,Nat.one_mul]
  have h2 := Nat.mul_le_mul_left 4 hb
  rw [← Nat.mul_assoc,← Nat.mul_assoc] at h2
  omega

theorem clear_pull (he : StrictMono e) (hz : Z ⊆ (Ico u n).image e)
    (hi : clear U r Z) :
    ∃ I ⊆ range n, free e U r I ∧ Z.card = I.card := by
  let I := (Ico u n).filter (fun i => e i ∈ Z)
  have heq : I.image e = Z := by
    ext x
    constructor
    · intro hx
      obtain ⟨i,hi',rfl⟩ := mem_image.mp hx
      exact (mem_filter.mp hi').2
    intro hx
    obtain ⟨i,hi',rfl⟩ := mem_image.mp (hz hx)
    exact mem_image.mpr ⟨i,mem_filter.mpr ⟨hi',hx⟩,rfl⟩
  refine ⟨I,fun _ h => mem_range.mpr (mem_Ico.mp (mem_filter.mp h).1).2,?_,?_⟩
  · intro i h1 l h2 hil hr ht
    exact hi _ (mem_filter.mp h1).2 _ (mem_filter.mp h2).2 (he hil) hr ht
  rw [← heq,card_image_of_injective _ he.injective]

theorem fit (he : StrictMono e) (ha : Set.range e ⊆ A) (hn : ¬small A U a b)
    (h1 : 0 < a) (h2 : 0 < b) : fits e (rate (4*a-1) (4*b)) U := by
  intro r j _
  obtain ⟨u,hu⟩ := clear_tail hn h1 r
  refine ⟨u+j*(4*a-1)*u,fun n h => ?_⟩
  let X := (Ico u n).image e
  have hx : late A u X := by
    intro x h'
    obtain ⟨i,hi,rfl⟩ := mem_image.mp h'
    exact ⟨ha ⟨i,rfl⟩,le_trans (mem_Ico.mp hi).1 (he.id_le _)⟩
  obtain ⟨Y,hy,hi,hc⟩ := hu X hx
  obtain ⟨I,hI,hf,heq⟩ := clear_pull he hy hi
  unfold X at hc
  rw [card_image_of_injective _ he.injective,Nat.card_Ico,heq] at hc
  exact ⟨I,hI,hf,slack (by omega) (by omega) (by omega) hc⟩

theorem witness (he : StrictMono e) (ha : Set.range e ⊆ A) (hp : positive U)
    (hq : 0 < q) (hn : ¬atMost A U p q) :
    ∃ X : Set ℕ, X ⊆ Set.range e ∧ above e p q X ∧ avoids X U := by
  unfold atMost at hn
  push Not at hn
  obtain ⟨c,hc,hn⟩ := hn
  have ht := fit he ha hn (Nat.succ_pos _) (Nat.mul_pos hc hq)
  rw [Nat.mul_add,Nat.mul_one,← Nat.mul_assoc,← Nat.mul_assoc,
    show 4*c*p+4-1 = 4*c*p+3 by omega] at ht
  obtain ⟨X,hx,hm,hu⟩ := realize he hp ht
  exact ⟨X,hx,round_down (by omega : 0 < 4*c) hq hm,hu⟩

end Erdos332.Quota.Hall

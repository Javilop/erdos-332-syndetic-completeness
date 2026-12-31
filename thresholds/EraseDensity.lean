import EraseMove

/-! A fixed test, chosen independently of the input, strictly extends positive upper Banach density. -/
namespace Erdos332.Quota.Erase
open Finset
open scoped Classical
set_option autoImplicit false

variable {A : Set ℕ} {e : ℕ → ℕ} {k n l z : ℕ}

theorem shift_count (he : StrictMono e) (A : Set ℕ) (n l z : ℕ) :
    n * ((Ico (z+e n) (z+l)).filter (· ∈ A)).card ≤
    ∑ t ∈ Ico z (z+l), hits {i | e i + t ∈ near A 0} n := by
  let P (t i : ℕ) := e i + t ∈ near A 0
  let X := (Ico (z+e n) (z+l)).filter (· ∈ A)
  let Y (i : ℕ) := (Ico z (z+l)).filter (fun t => P t i)
  have hc (i : ℕ) (hi : i ∈ range n) : X.card ≤ (Y i).card := by
    have hu := he (mem_range.mp hi)
    have hmap : Set.MapsTo (fun x => x-e i) X (Y i) := by
      intro x hx
      change x-e i ∈ Y i
      obtain ⟨hl,hh⟩ := mem_Ico.mp (mem_filter.mp hx).1
      exact mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega,by omega⟩,
        ⟨x,(mem_filter.mp hx).2,by omega,by omega⟩⟩
    apply card_le_card_of_injOn _ hmap
    intro x hx y hy heq
    have := (mem_Ico.mp (mem_filter.mp hx).1).1
    have := (mem_Ico.mp (mem_filter.mp hy).1).1
    dsimp only at heq
    omega
  calc
    _ = ∑ _i ∈ range n, X.card := by simp [X]
    _ ≤ ∑ i ∈ range n, (Y i).card := sum_le_sum hc
    _ = _ := (swap_counts P (Ico z (z+l)) (range n)).symm

theorem shift_hits (he : StrictMono e) (hk : 0 < k) (hl : 2*k*e n + 1 ≤ l)
    (hc : l < k * ((Ico z (z+l)).filter (· ∈ A)).card) :
    ∃ t, n ≤ (2*k) * hits {i | e i + t ∈ near A 0} n := by
  let f (t : ℕ) := hits {i | e i + t ∈ near A 0} n
  let Y := (Ico (z+e n) (z+l)).filter (· ∈ A)
  have hr : e n ≤ l := by
    have := Nat.le_mul_of_pos_left (e n) (show 0 < 2*k by omega)
    omega
  have hd : ((Ico z (z+l)).filter (· ∈ A)).card ≤ Y.card + e n := by
    have h1 := hits_split A (Nat.le_add_right z l)
    have h2 := hits_split A (show z+e n ≤ z+l by omega)
    have h3 := hits_loss A (Nat.le_add_right z (e n))
    unfold Y
    omega
  have ha : l ≤ 2*k*Y.card := by nlinarith only [hl,hc,Nat.mul_le_mul_left k hd]
  obtain ⟨t,_,ht⟩ := exists_max_image (Ico z (z+l)) f
    ⟨z,mem_Ico.mpr ⟨le_rfl,by omega⟩⟩
  have hb : n * Y.card ≤ l * f t := by
    calc
      _ ≤ ∑ i ∈ Ico z (z+l), f i := shift_count he A n l z
      _ ≤ ∑ _i ∈ Ico z (z+l), f t := sum_le_sum ht
      _ = _ := by simp
  refine ⟨t,?_⟩
  change n ≤ 2*k*f t
  apply Nat.le_of_mul_le_mul_left _ (by omega : 0 < l)
  nlinarith only [Nat.mul_le_mul_left n ha,Nat.mul_le_mul_left (2*k) hb]

theorem classical_case (he : StrictMono e) (h : ¬zeroBanach A) :
    movingAbove e 0 1 A := by
  unfold zeroBanach at h
  push Not at h
  obtain ⟨k,hk,h⟩ := h
  refine ⟨0,2*k,by omega,0,fun n _ => ?_⟩
  obtain ⟨l,hl,z,hc⟩ := h (2*k*e n+1)
  simpa only [mul_zero,zero_add,one_mul,mul_one] using shift_hits he hk hl hc

noncomputable def fixedList (g : ℕ → ℕ) := sample g (model 0)

theorem fixed_rule (g : ℕ → ℕ) :
    StrictMono (fixedList g) ∧ (∀ i, g i ≤ fixedList g i) ∧
    (∀ X, ¬zeroBanach X → movingAbove (fixedList g) 0 1 X) ∧
    (∃ X, zeroBanach X ∧ movingAbove (fixedList g) 0 1 X) ∧
    (∀ X, movingAbove (fixedList g) 0 1 X → HasBoundedGaps (D_A X)) := by
  have ha := threshold_sites (by decide : 0 < 1) (necessary model_zero)
  have he := sample_mono ha g
  exact ⟨he,sample_floor ha g,fun _ h => classical_case he h,
    ⟨Set.range (fixedList g),sample_sparse ha g,
      movable_above (full_above (by decide : 0 < 1) (Set.Subset.refl _))⟩,
    (mobile_optimal ha g 0 (by decide : 0 < 1)).mpr (necessary model_zero)⟩

end Erdos332.Quota.Erase

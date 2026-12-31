import HallLower
import HallUpper

/-! One universal family of lists, all positive masks and all upward closed objectives. -/
namespace Erdos332.Quota.Hall
open Finset Erase
open scoped Classical
set_option autoImplicit false

def valid (e : ℕ → ℕ) (A : Set ℕ) := StrictMono e ∧ Set.range e ⊆ A

variable {A U : Set ℕ} {p q : ℕ}

theorem one_mask (ha : cofinal A) (g : ℕ → ℕ) (hu : positive U) (hq : 0 < q) :
    atMost A U p q ↔ ∀ X, shifted (sample g A) p q X → ¬avoids X U := by
  refine ⟨fun h _ hx => force ha g h hx,?_⟩
  intro h
  by_contra hn
  obtain ⟨X,_,hx,hf⟩ := witness (sample_mono ha g) (sample_inside ha g) hu hq hn
  exact h X (shift_zero hx) hf

theorem best_mask (ha : cofinal A) (hu : positive U) (hq : 0 < q) :
    (∃ e, valid e A ∧ ∀ X, above e p q X → ¬avoids X U) ↔ atMost A U p q := by
  constructor
  · rintro ⟨e,⟨he,hr⟩,h⟩
    by_contra hn
    obtain ⟨X,_,hx,hf⟩ := witness he hr hu hq hn
    exact h X hx hf
  intro h
  let g : ℕ → ℕ := fun _ => 0
  exact ⟨sample g A,⟨sample_mono ha g,sample_inside ha g⟩,fun _ hx => force ha g h (shift_zero hx)⟩

variable {ι : Type*}

def possible (R : ι → Set ℕ) (p q : ι → ℕ) (Q : (ι → Set ℕ) → Prop) : Prop :=
  ∃ E : ι → ℕ → ℕ, (∀ i, valid (E i) (R i)) ∧ ∀ X : ι → Set ℕ,
    (∀ i, above (E i) (p i) (q i) (X i)) → Q (fun i => recurrent (X i))

def criterion (R : ι → Set ℕ) (p q : ι → ℕ) (Q : (ι → Set ℕ) → Prop) : Prop :=
  ∀ T : ι → Set ℕ, (∀ i, positive (T i) ∧ ¬atMost (R i) (T i) (p i) (q i)) →
    Q (fun i => survives (T i))

variable {R : ι → Set ℕ} {P D : ι → ℕ} {Q : (ι → Set ℕ) → Prop}

theorem needed (hd : ∀ i, 0 < D i) (hq : Monotone Q)
    (h : possible R P D Q) : criterion R P D Q := by
  obtain ⟨E,he,hf⟩ := h
  intro T ht
  choose X hx using fun i => witness (he i).1 (he i).2 (ht i).1 (hd i) (ht i).2
  have hin : (fun i => recurrent (X i)) ≤ (fun i => survives (T i)) := by
    intro i d h'
    exact ⟨h'.1,fun hh => (hx i).2.2 d hh h'.2⟩
  exact hq hin (hf X (fun i => (hx i).2.1))

theorem enough (hr : ∀ i, cofinal (R i)) (g : ι → ℕ → ℕ) (h : criterion R P D Q)
    (X : ι → Set ℕ) (hX : ∀ i, shifted (sample (g i) (R i)) (P i) (D i) (X i)) :
    Q (fun i => recurrent (X i)) := by
  have hb (i : ι) : ¬atMost (R i) (missing (X i)) (P i) (D i) :=
    fun ht => force (hr i) (g i) ht (hX i) (fun _ hd => hd.2)
  have := h (fun i => missing (X i)) (fun i => ⟨fun _ ht => ht.1,hb i⟩)
  simpa only [exact_remainder] using this

theorem classification (hr : ∀ i, cofinal (R i)) (hd : ∀ i, 0 < D i)
    (hq : Monotone Q) : possible R P D Q ↔ criterion R P D Q := by
  refine ⟨needed hd hq,fun h => ?_⟩
  let g : ι → ℕ → ℕ := fun _ _ => 0
  exact ⟨fun i => sample (g i) (R i),fun i => ⟨sample_mono (hr i) _,sample_inside (hr i) _⟩,
    fun X hx => enough hr g h X (fun i => shift_zero (hx i))⟩

theorem universal (hr : ∀ i, cofinal (R i)) (g : ι → ℕ → ℕ) (hd : ∀ i, 0 < D i)
    (hq : Monotone Q) : possible R P D Q ↔ ∀ X : ι → Set ℕ,
    (∀ i, shifted (sample (g i) (R i)) (P i) (D i) (X i)) →
      Q (fun i => recurrent (X i)) :=
  ⟨fun h => enough hr g (needed hd hq h),
    fun h => ⟨fun i => sample (g i) (R i),fun i => ⟨sample_mono (hr i) _,sample_inside (hr i) _⟩,
      fun X hx => h X (fun i => shift_zero (hx i))⟩⟩

end Erdos332.Quota.Hall

import HallJoint

/-! Exactly which common gap bounds can hold uniformly for all passing tuples? -/
namespace Erdos332.Quota.Hall
open Finset Erase
open scoped Classical
set_option autoImplicit false

theorem protect {A X : Set ℕ} {p q d : ℕ} (ha : cofinal A) (g : ℕ → ℕ)
    (hq : 0 < q) (hp : q ≤ 2*p) (hh : shifted (sample g A) p q X)
    (hd : 0 < d) (hD : (d : ℤ) ∈ D_A A) : (d : ℤ) ∈ D_A X := by
  have hp' : positive {d} := by simpa [positive] using hd
  have ht : atMost A {d} p q := by
    apply (best_mask ha hp' hq).mp
    refine ⟨Erase.sample g A,⟨Erase.sample_mono ha g,Erase.sample_inside ha g⟩,?_⟩
    exact fun _ hx hf => hf d rfl (Erase.preserves ha g (halve hq hp hx) hd hD)
  by_contra hn
  apply force ha g ht hh
  intro r hr
  rw [show r = d from hr]
  exact hn

variable {ι : Type*} {A : ι → Set ℕ} {p q : ι → ℕ} {m : ℕ}

def uniform (A : ι → Set ℕ) (p q : ι → ℕ) (m : ℕ) :=
  ∃ E : ι → ℕ → ℕ, (∀ i, valid (E i) (A i)) ∧ ∀ X : ι → Set ℕ,
    (∀ i, above (E i) (p i) (q i) (X i)) → width X m

theorem keep_width (ha : ∀ i, cofinal (A i)) (g : ι → ℕ → ℕ) (hq : ∀ i, 0 < q i)
    (hm : 0 < m) (hp : ∀ i, q i ≤ 2*p i) (hw : width A m)
    (X : ι → Set ℕ) (hx : ∀ i, shifted (sample (g i) (A i)) (p i) (q i) (X i)) :
    width X m := by
  apply (signed hm).mpr
  intro z hz
  obtain ⟨d,hd,hl,hr⟩ := (signed hm).mp hw z hz
  exact ⟨d,fun i => protect (ha i) (g i) (hq i) (hp i) (hx i) (by omega) (hd i),hl,hr⟩

theorem uniform_iff (ha : ∀ i, cofinal (A i)) (hp : ∀ i, p i < q i) (hm : 0 < m) :
    uniform A p q m ↔ (∀ i, q i ≤ 2*p i) ∧ width A m := by
  constructor
  · rintro ⟨E,he,hf⟩
    refine ⟨fun i => ?_,hf A (fun j => full_above (hp j) (he j).2)⟩
    by_contra hn
    obtain ⟨Y,_,hy,hbad⟩ := no_common (he i).1 hm (lt_of_not_ge hn)
    let X (j : ι) := if j = i then Y else A j
    have hh (j : ι) : above (E j) (p j) (q j) (X j) := by
      by_cases hj : j = i
      · subst j
        simpa [X] using hy
      simpa [X,hj] using full_above (hp j) (he j).2
    apply hbad
    intro z
    obtain ⟨d,hd,hl,hr⟩ := hf X hh z
    exact ⟨d,by simpa [X] using hd i,hl,hr⟩
  rintro ⟨h,hw⟩
  let g : ι → ℕ → ℕ := fun _ _ => 0
  exact ⟨fun i => sample (g i) (A i),fun i => ⟨sample_mono (ha i) _,sample_inside (ha i) _⟩,
    fun X hx => keep_width ha g (fun i => Nat.zero_lt_of_lt (hp i)) hm h hw X
      (fun i => shift_zero (hx i))⟩

end Erdos332.Quota.Hall

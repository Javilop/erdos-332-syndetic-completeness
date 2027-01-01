import TailTest

namespace Erdos332.Quota.Law.Fixed.Inspection.Tail
set_option autoImplicit false

/-! A depth-k failure consists of k missing lengths. The first
tolerance is one. Each subsequent tolerance is priced by the preceding
missing length. The length at each step must reach its tolerance. -/

open scoped Classical

def priceAt (r : ℕ) := if r = 0 then 1 else allowance r

theorem jump (r : ℕ) : 8*r+1 ≤ priceAt r := by
  by_cases h : r = 0
  · simp [priceAt,h]
  have hr : r ≤ r*r := Nat.le_mul_of_pos_right _ (by omega)
  have hc : 1 ≤ r*r := by omega
  have hh : 4*r ≤ spanTime r := by unfold spanTime; nlinarith
  have hv : 4 ≤ spanTime r := by omega
  rw [priceAt,ite_eq_right h,allowance]
  nlinarith

theorem cost_mono : Monotone priceAt := by
  intro r t h
  by_cases hz : r = 0
  · rw [hz,priceAt,ite_eq_left rfl]
    have := jump t
    omega
  have ht : t ≠ 0 := by omega
  rw [priceAt,ite_eq_right hz,priceAt,ite_eq_right ht]
  exact allot_mono h

def valid (k R : ℕ) (s : ℕ → ℕ) :=
  s 0 = 0 ∧ ∀ i < k, priceAt (s i) ≤ s (i+1) ∧ s (i+1) ≤ R

def test (A : Set ℕ) (N k R : ℕ) :=
  ∀ s, valid k R s → ∃ i < k, stripe A N (s (i+1)) (priceAt (s i))

def inspect (A : Set ℕ) (k R : ℕ) :=
  test (trim A R) (horizon R) k R

theorem mono_stripe {A : Set ℕ} {N t r m : ℕ}
    (h : stripe A N t m) (hr : r ≤ t) : stripe A N r m := by
  obtain ⟨x, ⟨hx,hy⟩, hz⟩ := h
  refine ⟨x,⟨fun i hi => ?_,fun i j he hj => hy i j he (lt_of_lt_of_le hj hr)⟩,
    fun z he => hz z (he.trans hr)⟩
  obtain ⟨hl,hu,ha⟩ := hx i (by omega)
  exact ⟨by omega,hu,ha⟩

theorem deeper {A : Set ℕ} {N k l R : ℕ} (h : test A N k R) (hk : k ≤ l) :
    test A N l R := by
  intro s hs
  obtain ⟨i,hi,he⟩ := h s ⟨hs.1,fun j hj => hs.2 j (by omega)⟩
  exact ⟨i,by omega,he⟩

theorem one (A : Set ℕ) (R : ℕ) (hR : 0 < R) :
    inspect A 1 R ↔ stripe (trim A R) (horizon R) R 1 := by
  constructor
  · intro h
    let s (i : ℕ) := if i = 0 then 0 else R
    have hs : valid 1 R s := by
      refine ⟨rfl,fun i hi => ?_⟩
      have : i = 0 := by omega
      simpa [this,s,priceAt] using (show 1 ≤ R from hR)
    obtain ⟨i,hi,he⟩ := h s hs
    have : i = 0 := by omega
    simpa [this,s,priceAt] using he
  intro h s hs
  exact ⟨0,by decide,by rw [hs.1]; exact mono_stripe h (hs.2 0 (by decide)).2⟩

theorem two (A : Set ℕ) (R : ℕ) : inspect A 2 R ↔ pass A R := by
  let B := trim A R
  let j := obstruction B R
  have hj : firstMiss B R j := Nat.find_spec _
  have hp := hj.1
  have he : priceAt j = allowance j := ite_eq_right hp.ne'
  have hm := jump j
  change inspect A 2 R ↔ tolerance A R ≤ allowance j
  rw [← tol_trim, ← he]
  constructor
  · intro h
    by_cases hR : priceAt j ≤ R
    · let s (i : ℕ) := if i = 0 then 0 else if i = 1 then j else R
      have hs : valid 2 R s := by
        refine ⟨rfl,fun i hi => ?_⟩
        rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl
        · exact ⟨hp,by change j ≤ R; omega⟩
        exact ⟨hR, le_rfl⟩
      obtain ⟨i,hi,hx⟩ := h s hs
      rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl
      · exact False.elim ((hj.2.resolve_left (by omega)) hx)
      exact (tol_iff (by omega) hR).mpr hx
    exact (ranges B R).2.2.2.trans (lt_of_not_ge hR)
  intro h s hs
  have h0 := hs.2 0 (by decide)
  have h1 := hs.2 1 (by decide)
  by_cases hf : stripe B (horizon R) (s 1) 1
  · exact ⟨0,by decide,by rw [hs.1];exact hf⟩
  have hj' : j ≤ s 1 := Nat.find_min' (miss_exists B R)
    ⟨lt_of_lt_of_le (by have := jump (s 0); omega) h0.1,Or.inr hf⟩
  have hR := ((cost_mono hj').trans h1.1).trans h1.2
  exact ⟨1,by decide,bigger (cost_mono hj') (mono_stripe ((tol_iff (by omega) hR).mp h) h1.2)⟩

end Erdos332.Quota.Law.Fixed.Inspection.Tail

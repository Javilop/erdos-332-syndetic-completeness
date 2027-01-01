import TailDepth

namespace Erdos332.Quota.Law.Fixed.Inspection.Tail
set_option autoImplicit false

/-! The depth is fixed before the radius. Horizons may vary with
the radius and with the input. No speed of recurrence is assumed. -/

variable {A B : Set ℕ} {N k R : ℕ}

theorem stronger (h : A ⊆ B) (hN : N ≤ R) {L : ℕ} (ht : test A N k L) :
    test B R k L := by
  intro s hs
  obtain ⟨i,hi,hu⟩ := ht s hs
  obtain ⟨x,⟨hx,hy⟩,hz⟩ := stripe_more h hu
  refine ⟨i,hi,x,⟨fun j hj => ?_,hy⟩,hz⟩
  obtain ⟨h1,h2,h3⟩ := hx j hj
  exact ⟨h1,lt_of_lt_of_le h2 hN,h3⟩

def lateSamples (A : Set ℕ) (k : ℕ) :=
  ∀ C, ∃ R ≥ C, ∃ N, test (trim A R) N k R

theorem bad_chain (h : ¬HasBoundedGaps (D_A A)) :
    ∃ s : ℕ → ℕ, s 0 = 0 ∧ ∀ i, priceAt (s i) ≤ s (i+1) ∧
      ∀ N, ¬stripe A N (s (i+1)) (priceAt (s i)) := by
  have fall (r : ℕ) : ∃ t ≥ priceAt r, ∀ N, ¬stripe A N t (priceAt r) := by
    have hm : 0 < priceAt r := by have := jump r; omega
    by_contra! hf
    apply h
    refine ⟨_,hm,frequent_stripe hm ?_⟩
    intro l
    exact ⟨l+priceAt r,by omega,hf _ (by omega)⟩
  choose f hf using fall
  let s : ℕ → ℕ := Nat.rec 0 (fun _ x => f x)
  exact ⟨s,rfl,fun i => hf (s i)⟩

theorem sufficient (h : lateSamples A k) : HasBoundedGaps (D_A A) := by
  by_contra hn
  obtain ⟨s,hz,hs⟩ := bad_chain hn
  have hinc : StrictMono s := strictMono_nat_of_lt_succ fun i => by
    have := (hs i).1
    have := jump (s i)
    omega
  obtain ⟨r,hr,u,ht⟩ := h (s k)
  have he := stronger (show trim A r ⊆ A from fun _ p => p.2) le_rfl ht
  obtain ⟨i,_,h'⟩ := he s ⟨hz,fun i hi => ⟨(hs i).1,(hinc.monotone hi).trans hr⟩⟩
  exact (hs i).2 u h'

def stable (A : Set ℕ) := ∃ k t, ∀ R ≥ t, inspect A k R

def translated (A : Set ℕ) := ∃ k, ∀ t, ∃ R ≥ t, ∃ u,
    test (trim A (u+R)) (u+horizon R) k R

theorem stable_translated (h : stable A) : translated A := by
  obtain ⟨k,t,ht⟩ := h
  refine ⟨k,fun u => ⟨u+t,by omega,0,?_⟩⟩
  rw [zero_add,zero_add]
  exact ht (u+t) (by omega)

theorem translated_sound (h : translated A) : HasBoundedGaps (D_A A) := by
  obtain ⟨k,hk⟩ := h
  apply sufficient (k := k)
  intro t
  obtain ⟨r,hr,u,hu⟩ := hk t
  have hs : trim A (u+r) ⊆ trim A r := fun _ p => ⟨(Nat.le_add_left _ _).trans p.1,p.2⟩
  exact ⟨r,hr,_,stronger hs le_rfl hu⟩

theorem stable_sound (h : stable A) : HasBoundedGaps (D_A A) :=
  translated_sound (stable_translated h)

theorem local_test (h : ∀ i < N, i ∈ A ↔ i ∈ B) :
    test A N k R ↔ test B N k R := by
  constructor
  · intro ht s hs
    obtain ⟨i,hi,hx⟩ := ht s hs
    exact ⟨i,hi,local_stripe h hx⟩
  intro ht s hs
  obtain ⟨i,hi,hx⟩ := ht s hs
  exact ⟨i,hi,local_stripe (fun i hi => (h i hi).symm) hx⟩

theorem same_trim {t : ℕ} (h : ∀ i ≥ t, i ∈ A ↔ i ∈ B) (hr : t ≤ R) :
    trim A R = trim B R := by
  ext i
  exact ⟨fun p => ⟨p.1,(h i (hr.trans p.1)).mp p.2⟩,fun p => ⟨p.1,(h i (hr.trans p.1)).mpr p.2⟩⟩

theorem transfer {t : ℕ} (h : ∀ i ≥ t, i ∈ A ↔ i ∈ B) :
    (stable A → stable B) ∧ (translated A → translated B) := by
  constructor
  · rintro ⟨l,x,hx⟩
    refine ⟨l,t+x,fun r hr => ?_⟩
    unfold inspect
    rw [← same_trim h (by omega : t ≤ r)]
    exact hx _ (by omega)
  rintro ⟨l,hl⟩
  refine ⟨l,fun x => ?_⟩
  obtain ⟨r,hr,u,hu⟩ := hl (t+x)
  rw [same_trim h (by omega : t ≤ u+r)] at hu
  exact ⟨r,by omega,u,hu⟩

end Erdos332.Quota.Law.Fixed.Inspection.Tail

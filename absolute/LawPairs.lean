import LawDirect

/-! A monotone finite observation, if sound in the limit, cannot accept
arbitrarily late single pairs of a fixed type over a bounded base. -/
namespace Erdos332.Quota.Law
set_option autoImplicit false

abbrev Rule := ℕ → ℕ → Set ℕ → Prop

def upward (R : Rule) : Prop := ∀ p n, Monotone (R p n)
def localRule (R : Rule) : Prop :=
  ∀ p n, ∃ u : ℕ, ∀ A B, (∀ x < u, x ∈ A ↔ x ∈ B) → (R p n A ↔ R p n B)
def reliable (R : Rule) : Prop :=
  ∀ p A, (often fun n => R p n A) → HasBoundedGaps (D_A A)

def plus (P : Set ℕ) (x d : ℕ) : Set ℕ :=
  {y | y ∈ P ∨ y = x ∨ y = x+d}

def copies (P : Set ℕ) (x : ℕ → ℕ) (d : ℕ) : Set ℕ :=
  {y | y ∈ P ∨ ∃ i, y = x i ∨ y = x i + d}

def distant (x : ℕ → ℕ) (d : ℕ) : Prop := ∀ i, x i + d + i < x (i+1)

variable {x : ℕ → ℕ} {d q : ℕ} {P : Set ℕ} {R : Rule}

theorem distant_mono (h : distant x d) : StrictMono x :=
  strictMono_nat_of_lt_succ fun i => by have := h i;omega

theorem distant_across (h : distant x d) {i j : ℕ} (hij : i < j) : x i + d + i < x j :=
  lt_of_lt_of_le (h i) ((distant_mono h).monotone hij)

theorem distant_not_good (hf : P.Finite) (h : distant x d) :
    ¬HasBoundedGaps (D_A (copies P x d)) := by
  rintro ⟨m,hm,hw⟩
  obtain ⟨C,hC⟩ := hf.bddAbove
  obtain ⟨v,hv,hl,_⟩ := (unsigned hm).mp hw (d+1) (by omega)
  obtain ⟨a,b,ha,hb,hx,hy,hv'⟩ := (mem_iff _ _).mp hv (C+x v+d+1)
  obtain ⟨i,hi⟩ := Or.resolve_left ha (fun h' => (not_lt_of_ge (hC h')) (by omega))
  obtain ⟨j,hj⟩ := Or.resolve_left hb (fun h' => (not_lt_of_ge (hC h')) (by omega))
  have hjv : v < j := by
    by_contra hn
    have := (distant_mono h).monotone (le_of_not_gt hn)
    omega
  rcases lt_or_ge j i with hj'|hj'
  · have := distant_across h hj'
    omega
  have := (distant_mono h).monotone hj'
  omega

theorem late_pair (hm : upward R) (hs : reliable R) (hf : P.Finite) (p d : ℕ) :
    ∃ C, ∀ n ≥ C, ∀ y ≥ C, ¬R p n (plus P y d) := by
  by_contra! hn
  choose date h1 site h2 h3 using hn
  let bound : ℕ → ℕ := Nat.rec 0 (fun j u => site u + d + j + 1)
  let a : ℕ → ℕ := fun i => site (bound i)
  have he : distant a d := by
    intro i
    exact h2 (bound (i+1))
  apply distant_not_good hf he
  apply hs p
  intro K
  have hK : K ≤ bound K := by
    cases K with
    | zero => exact le_rfl
    | succ k =>
      change k+1 ≤ site (bound k)+d+k+1
      omega
  refine ⟨date (bound K),hK.trans (h1 _),?_⟩
  apply hm p _ _ (h3 (bound K))
  intro y hy
  exact Or.imp_right (fun h => ⟨K,h⟩) hy

theorem compact_nat (Q : ℕ → ℕ → Prop) (h : ∀ i, ∃ C, ∀ n ≥ C, Q i n) (K : ℕ) :
    ∃ C, ∀ n ≥ C, ∀ i < K, Q i n := by
  induction K with
  | zero => exact ⟨0,fun _ _ _ hi => (not_lt_of_ge (Nat.zero_le _) hi).elim⟩
  | succ k ih =>
    obtain ⟨C,hC⟩ := ih
    obtain ⟨D,hD⟩ := h k
    refine ⟨max C D,?_⟩
    intro n hn i hi
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hh|hh
    · exact hC n (by omega) i hh
    exact hh.symm ▸ hD n (by omega)

theorem late_batch (hm : upward R) (hs : reliable R) (hf : P.Finite) (d K : ℕ) :
    ∃ C, ∀ n ≥ C, ∀ p < K, ∀ y ≥ C, ¬R p n (plus P y d) := by
  choose limit h using fun p => late_pair hm hs hf p d
  obtain ⟨C,hC⟩ := ((Set.finite_Iic K).image limit).bddAbove
  refine ⟨C,?_⟩
  intro n hn p hp y hy
  have hx : limit p ≤ C := hC ⟨p,hp.le,rfl⟩
  exact h p n (hx.trans hn) y (hx.trans hy)

end Erdos332.Quota.Law

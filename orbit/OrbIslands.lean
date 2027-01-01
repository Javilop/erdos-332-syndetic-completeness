import OrbPairs
namespace Erdos332.Orbit
open scoped Classical
set_option autoImplicit false

/-- A single island of each shape, with the two shoulders clear. -/
def islands (a : Tape) :=
  ∀ R d : ℕ, 0 < d → ∃ s : ℕ, ∀ i ≤ R+d+R, a (s+i) = true ↔ i = R ∨ i = R+d

theorem island_language {a : Tape} (ha : islands a) {h : ℕ} (x : Counters h) :
    ∃ n, pattern x = readAt a h n := by
  let l := min x.1.val x.2.val
  let r := max x.1.val x.2.val
  let d := if l < r then r-l else h+2
  have hd : 0 < d := by unfold d; split <;> omega
  have hl : l ≤ h+1 := by unfold l; omega
  obtain ⟨s,hs⟩ := ha (h+1) d hd
  refine ⟨s+(h+1-l),?_⟩
  funext i
  apply Bool.eq_iff_iff.mpr
  unfold pattern readAt
  rw [decide_eq_true_iff,add_assoc,hs _ (by omega)]
  unfold d l r
  split <;> omega

theorem island_models {a : Tape} (ha : islands a) (h : ℕ) : test a h 1 :=
  two_marks (island_language ha)

def archipelago (L g : ℕ → ℕ) : Set ℕ :=
  {u | ∃ n, u = L n ∨ u = L n + g n}

def visits (g : ℕ → ℕ) := ∀ d : ℕ, 0 < d → ∀ t : ℕ, ∃ n ≥ t, g n = d

theorem clear_islands {L g : ℕ → ℕ} (hv : visits g)
    (hp : ∀ i, L i + g i + i + 1 ≤ L (i+1)) :
    islands (bit (archipelago L g)) := by
  have hm : Monotone L := monotone_nat_of_le_succ (fun i => by have := hp i; omega)
  intro R d hd
  obtain ⟨n,hn,he⟩ := hv d hd (R+1)
  have hlo : R ≤ L n := by
    have := hp (n-1)
    rw [Nat.sub_add_cancel (by omega)] at this
    omega
  refine ⟨L n-R,?_⟩
  intro i hi
  rw [bit_true]
  constructor
  · rintro ⟨j,hj⟩
    rcases lt_trichotomy j n with hjn|hjn|hjn
    · have hje := hp j
      have hnx := hp (n-1)
      rw [Nat.sub_add_cancel (by omega)] at hnx
      by_cases hj' : j = n-1
      · subst j
        omega
      have := hm (show j+1 ≤ n-1 by omega)
      omega
    · subst j
      omega
    · have := hm (show n+1 ≤ j by omega)
      have := hp n
      omega
  intro hh
  exact ⟨n,by omega⟩

theorem island_width {L g : ℕ → ℕ} (hv : visits g)
    (hp : ∀ i, L i + g i + i + 1 ≤ L (i+1)) :
    width (archipelago L g) 1 :=
  (sharp _ _).mp (island_models (clear_islands hv hp))

end Erdos332.Orbit

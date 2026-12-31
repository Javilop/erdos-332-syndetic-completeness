import QuotaMajority

/-! Completeness at each width, even on a simple prescribed family of lists. -/
namespace Erdos332.Quota
open Finset
open scoped Classical
set_option autoImplicit false

variable {e : ℕ → ℕ} {m t : ℕ} {A : Set ℕ}

theorem one_of_two (B : Set ℕ) {j : ℕ} (h : 2*j ∈ B → 2*j+1 ∉ B) :
    hits B (2*(j+1)) ≤ hits B (2*j) + 1 := by
  rw [hits_split B (show 2*j ≤ 2*(j+1) by omega)]
  apply Nat.add_le_add_left
  apply Finset.card_le_one.mpr
  intro x hx y hy
  obtain ⟨hl,ha⟩ := mem_filter.mp hx
  obtain ⟨hr,hb⟩ := mem_filter.mp hy
  obtain ⟨hl1,hl2⟩ := mem_Ico.mp hl
  obtain ⟨hr1,hr2⟩ := mem_Ico.mp hr
  by_contra hn
  rcases lt_or_gt_of_ne hn with h1|h1
  · exact h (by rwa [← show x = 2*j by omega]) (by rwa [← show y = 2*j+1 by omega])
  exact h (by rwa [← show y = 2*j by omega]) (by rwa [← show x = 2*j+1 by omega])

theorem many_pairs (B : Set ℕ) {s l : ℕ}
    (h : ∀ j, s ≤ j → j < s+l → 2*j ∈ B → 2*j+1 ∉ B) :
    hits B (2*(s+l)) ≤ 2*s+l := by
  induction l with
  | zero =>
    simp only [Nat.add_zero]
    exact (card_filter_le _ _).trans (card_range _).le
  | succ l ih =>
    have h1 := ih (fun j hj hk => h j hj (by omega))
    have h2 := one_of_two B (j := s+l) (h (s+l) (by omega) (by omega))
    rw [add_assoc s l 1] at h2
    omega

theorem block_price (hg : grid e m) {I : Finset ℕ}
    (hi : I ⊆ range (2*start (t+1)))
    (hf : free e (Set.Ico (label t) (label t+m)) (label t+m) I) :
    I.card ≤ 2*start t + (t+1)*(start t+1) := by
  rw [← hits_full hi (I : Set ℕ) (fun _ => Iff.rfl),start]
  apply many_pairs
  intro j hj hj' ha hb
  have hd := hg t j hj (by rw [start]; exact hj')
  exact hf (2*j) ha _ hb (by omega) hd.2.le hd

theorem grid_half (hg : grid e m) : halfTest e m := by
  intro z hz k N
  let t := Nat.pair (z-1) (k+N)
  have ht : k+N ≤ t := Nat.right_le_pair _ _
  have hx : label t = z := by
    unfold label t
    rw [Nat.unpair_pair]
    dsimp
    omega
  have hs : t+1 ≤ start (t+1) := start_strict.id_le _
  refine ⟨2*start (t+1),by omega,?_⟩
  rw [← hx]
  intro I hi hf
  have hu := block_price hg hi hf
  have h1 := Nat.mul_le_mul_left k hu
  have h2 := Nat.mul_le_mul_right (start t) (show k ≤ t by omega)
  rw [start]
  nlinarith only [h1,h2,Nat.zero_le t,Nat.zero_le (start t)]

theorem full_majority (h : Set.range e ⊆ A) : majority e A := by
  refine ⟨1,by decide,0,fun n _ => ?_⟩
  have hall (i : ℕ) : i ∈ e ⁻¹' A := h ⟨i,rfl⟩
  simp [hits,hall]

theorem complete_width (A : Set ℕ) {m : ℕ} (hm : 0 < m) :
    exactWidth A m ↔ ∃ e : ℕ → ℕ, StrictMono e ∧ halfTest e m ∧ majority e A := by
  constructor
  · intro h
    obtain ⟨e,he,ha,hg⟩ := grid_exists h
    exact ⟨e,he,grid_half hg,full_majority ha⟩
  rintro ⟨e,he,hh,ha⟩
  exact (cap_equivalence he hm).mp hh A ha

def erdos_332.answer (A : Set ℕ) : Prop :=
  ∃ (e L : ℕ → ℕ), StrictMono e ∧ passes e L ∧ meets e L A

theorem erdos_332 (A : Set ℕ) : erdos_332.answer A → HasBoundedGaps (D_A A) := by
  rintro ⟨e,L,he,hp,ha⟩
  exact sufficient he hp ha

theorem exhaustive (A : Set ℕ) : erdos_332.answer A ↔ HasBoundedGaps (D_A A) := by
  refine ⟨erdos_332 A,?_⟩
  rintro ⟨m,hm,hw⟩
  obtain ⟨e,he,hh,ha⟩ := (complete_width A hm).mp hw
  obtain ⟨p,hp,h⟩ := (quota_iff e A).mp ha
  have hq := (fixed_classification he _ hm).mp (cap_implies hh hp)
  exact ⟨e,quota p,he,(classification he _).mpr (fun B hB => ⟨m,hm,hq B hB⟩),h⟩

end Erdos332.Quota

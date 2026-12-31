import LawMenu

/-! A single cut causes a small loss in every cell simultaneously,
on infinitely many dates at once. -/
namespace Erdos332.Quota.Law
open Finset
open scoped Classical
set_option autoImplicit false

noncomputable def failRow (E : ℕ → Set ℕ) (t L : ℕ) (r : Panel) :=
  r.toFinset.biUnion (failCell E t L)
def cheap (D : Set ℕ) (L : ℕ) (r : Panel) :=
  ∀ s ∈ r, L*count (tape D) s ≤ s.length

variable {E : ℕ → Set ℕ} {u c m t L K : ℕ}

theorem row_fails (h : ∀ x : ℕ, ((K+1)*L) * ((range t).filter fun i => x ∈ E i).card ≤ t)
    (r : Panel) : (K+1)*(failRow E t L r).card ≤ r.length * t := by
  calc
    _ ≤ (K+1) * ∑ s ∈ r.toFinset, (failCell E t L s).card :=
      Nat.mul_le_mul_left _ (card_biUnion_le ..)
    _ = _ := mul_sum ..
    _ ≤ ∑ _s ∈ r.toFinset, t := sum_le_sum (fun s _ => bad_count h s)
    _ = r.toFinset.card*t := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ (List.toFinset_card_le r)

theorem row_cut (h : ∀ x : ℕ, ((K+1)*L) * ((range t).filter fun i => x ∈ E i).card ≤ t)
    (ht : 0 < t) (r : Panel) (hk : r.length ≤ K) :
    ∃ i : Fin t, cheap (E i) L r := by
  have hh : ¬ range t ⊆ failRow E t L r := by
    intro hn
    have hu : t ≤ (failRow E t L r).card := (card_range t).symm.le.trans (card_le_card hn)
    have h1 := (Nat.mul_le_mul_left (K+1) hu).trans (row_fails h r)
    have h2 := Nat.mul_le_mul_right t hk
    rw [Nat.succ_mul] at h1
    omega
  obtain ⟨i,hi,hu⟩ := not_subset.mp hh
  refine ⟨⟨i,mem_range.mp hi⟩,?_⟩
  intro s hs
  by_contra hn
  exact hu (mem_biUnion.mpr ⟨s,List.mem_toFinset.mpr hs,mem_filter.mpr ⟨hi,lt_of_not_ge hn⟩⟩)

theorem simultaneous {A : Set ℕ} (hA : nullDensity A) {r : ℕ → Panel}
    (hk : ∀ n, (r n).length ≤ K) {P : ℕ → Prop} (hp : often P)
    (c : ℕ) (hm : 0 < m) (hL : 0 < L) :
    ∃ i, often fun n => P n ∧ cheap (erased A c m i) L (r n) := by
  obtain ⟨t,ht,h⟩ := low_menu hA hm hL K c
  have hh : often fun n => ∃ i : Fin t, P n ∧ cheap (erased A c m i) L (r n) := by
    intro N
    obtain ⟨n,hn,hp'⟩ := hp N
    obtain ⟨i,hi⟩ := row_cut h ht (r n) (hk n)
    exact ⟨n,hn,_,hp',hi⟩
  obtain ⟨i,hi⟩ := finite_choice hh
  exact ⟨i,hi⟩

theorem difference_count (X D : Set ℕ) (s : Cell) :
    count (tape X) s ≤ count (tape (X \ D)) s + count (tape D) s := by
  induction s with
  | nil => exact le_rfl
  | cons i l ih =>
    simp only [count]
    have hh : bit (tape X) i ≤ bit (tape (X \ D)) i + bit (tape D) i := by
      by_cases hx : i ∈ X <;> by_cases hd : i ∈ D <;> simp [bit,tape,hx,hd]
    omega

def keep (p j : ℕ) (r : Panel) (B : Set ℕ) : Prop :=
  ∀ s ∈ r, (2*p+1)*(j+1)*s.length + s.length ≤ 4*p*(j+1)*count (tape B) s

def factor (p j : ℕ) := 4*p*(j+1)*(j+2)

theorem keep_step {p j : ℕ} {X D : Set ℕ} {r : Panel}
    (h : keep p j r X) (hd : cheap D (factor p j) r) :
    keep p (j+1) r (X \ D) := by
  intro s hs
  have h1 := Nat.mul_le_mul_left (j+2) (h _ hs)
  have h2 := Nat.mul_le_mul_left (factor p j) (difference_count X D s)
  have h3 := hd s hs
  unfold factor at h2 h3
  apply Nat.le_of_mul_le_mul_left _ (Nat.succ_pos j)
  nlinarith only [h1,h2,h3]

theorem keep_first {p : ℕ} {X : Set ℕ} {r : Panel} (hp : 0 < p)
    (h : wins (tape X) p r) : keep p 0 r X := by
  intro s hs
  have hh := h s hs
  unfold atLevel price at hh
  rw [max_eq_right hp] at hh
  nlinarith only [hh]

theorem keep_last {p j : ℕ} {B : Set ℕ} {r : Panel} (hp : 0 < p)
    (h : keep p j r B) : wins (tape B) (2*p) r := by
  intro s hs
  unfold atLevel price
  rw [max_eq_right (by omega : 1 ≤ 2*p)]
  apply Nat.le_of_mul_le_mul_left _ (Nat.succ_pos j)
  nlinarith only [h s hs,Nat.zero_le s.length]

end Erdos332.Quota.Law

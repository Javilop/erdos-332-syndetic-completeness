import LawDense

/-! Exact classification for the upper limit of row minima. -/
namespace Erdos332.Quota.Law
open Finset
open scoped Classical
set_option autoImplicit false

def certifies (R : ℕ → Panel) (A : Set ℕ) :=
  majorityAt R (tape A) ∧ ∀ B, majorityAt R (tape B) → HasBoundedGaps (D_A B)

def fitsBudget (b : ℕ → ℕ) (A : Set ℕ) :=
  ∃ (R : ℕ → Panel) (f : ℕ → ℕ), StrictMono f ∧
    (∀ n, (R n).length ≤ b (f n)) ∧ certifies R A

theorem as_filter (a : Tape) (s : Cell) :
    count a s = (s.filter a).length := by
  induction s with
  | nil => rfl
  | cons i l ih =>
    cases h : a i <;> simp [count,bit,h,ih,Nat.add_comm]

theorem as_card (A : Set ℕ) (S : Finset ℕ) :
    count (tape A) S.toList = (S.filter (· ∈ A)).card := by
  rw [as_filter, ← List.toFinset_card_of_nodup (List.Nodup.filter _ (nodup_toList S)),
    List.toFinset_filter,toList_toFinset]
  apply congrArg Finset.card
  exact filter_congr (fun i _ => tape_reads A i)

theorem score_half {a : Tape} {p : ℕ} {s : Cell} (hp : 0 < p) (h : atLevel a p s) :
    s.length ≤ 2*count a s := by
  unfold atLevel price at h
  rw [max_eq_right hp] at h
  apply Nat.le_of_mul_le_mul_left _ hp
  nlinarith only [h,Nat.zero_le s.length]

theorem dense_support {A : Set ℕ} (h : ¬nullDensity A) :
    ∃ R, (∀ n, (R n).length = 1) ∧ certifies R A := by
  unfold nullDensity at h
  push Not at h
  obtain ⟨k,hk,h⟩ := h
  choose len hl startAt hs using h
  let S (i : ℕ) := points A (startAt i) (len i)
  let R (i : ℕ) := [(S i).toList]
  refine ⟨R,fun _ => rfl,⟨1,by decide,?_⟩,?_⟩
  · intro N
    refine ⟨N,le_rfl,?_⟩
    intro s hh
    have he : s = (S N).toList := List.mem_singleton.mp hh
    have hf : (S N).filter (· ∈ A) = S N :=
      filter_true_of_mem (fun _ hx => (mem_filter.mp hx).2)
    unfold atLevel
    rw [he,as_card,hf,length_toList]
    simp [price]
  intro B hB
  apply density_good
  intro hn
  obtain ⟨N,hN⟩ := hn (2*k) (by omega)
  obtain ⟨p,hp,hw⟩ := hB
  obtain ⟨i,hi,hu⟩ := hw N
  have hc := score_half hp (hu (S i).toList List.mem_cons_self)
  rw [length_toList,as_card] at hc
  have hsub : (S i).filter (· ∈ B) ⊆ points B (startAt i) (len i) := by
    intro x hx
    obtain ⟨h1,h2⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨(mem_filter.mp h1).1,h2⟩
  have hh := hN (len i) (hi.trans (hl i)) (startAt i)
  have he : len i < k*(S i).card := hs i
  have h2 := Nat.mul_le_mul_left (2*k) (card_le_card hsub)
  have h3 := Nat.mul_le_mul_left k hc
  nlinarith only [hh,he,h2,h3]

theorem bounded_iff (A : Set ℕ) :
    (∃ (R : ℕ → Panel) (K : ℕ), (∀ n, (R n).length ≤ K) ∧ certifies R A) ↔
      ¬nullDensity A := by
  constructor
  · rintro ⟨R,K,hk,ha,hs⟩ hn
    obtain ⟨B,_,hb,hu⟩ := bounded_misses hn hk ha
    exact hu (hs B hb)
  intro h
  obtain ⟨R,hh,ha⟩ := dense_support h
  exact ⟨R,1,fun n => (hh n).le,ha⟩

theorem budget_split {b : ℕ → ℕ} (hb : ∀ i, 0 < b i) (A : Set ℕ) :
    fitsBudget b A ↔ (if unlimited b then HasBoundedGaps (D_A A) else ¬nullDensity A) := by
  split
  next hu =>
    constructor
    · rintro ⟨R,f,_,_,ha,hs⟩
      exact hs A ha
    intro h
    obtain ⟨f,hf,hb'⟩ := choose_dates hu
    refine ⟨board (tape A),f,hf,?_,(direct A).mpr h,transferred _⟩
    intro n
    exact (form _ n).2.1.le.trans ((depth_bounds _ n).2.trans (hb' n).2)
  next hu =>
    unfold unlimited at hu
    push Not at hu
    obtain ⟨K,hK⟩ := hu
    constructor
    · rintro ⟨R,f,_,hh,hs⟩
      exact (bounded_iff A).mp ⟨R,K,fun n => (hh n).trans (hK _).le,hs⟩
    intro h
    obtain ⟨R,hh,ha⟩ := dense_support h
    exact ⟨R,id,strictMono_id,fun n => (hh n).le.trans (hb _),ha⟩

end Erdos332.Quota.Law

import LawCut

/-! Freeze any bounded-size observer on an input of zero upper
Banach density. Some subinput has a positive margin but is bad. -/
namespace Erdos332.Quota.Law
set_option autoImplicit false

def hole (B A : Set ℕ) (z m : ℕ) : Prop :=
  ∀ x ∈ B, ∀ y ∈ A, y+z ≤ x → y+z+m ≤ x

structure Stage (r : ℕ → Panel) (A : Set ℕ) (p j : ℕ) where
  pool : Set ℕ
  sub : pool ⊆ A
  frequent : often (fun n => keep p j (r n) pool)
  fence : ℕ

variable {p K : ℕ} {A : Set ℕ} {r : ℕ → Panel}

theorem renew (hA : nullDensity A) (hp : 0 < p) (hk : ∀ n, (r n).length ≤ K)
    (j : ℕ) (s : Stage r A p j) :
    ∃ t : Stage r A p (j+1), t.pool ⊆ s.pool ∧ s.fence ≤ t.fence ∧
      (∀ x < t.fence, x ∈ s.pool → x ∈ t.pool) ∧
      (∃ n ≥ j, keep p j (r n) s.pool ∧ ∀ x ∈ (r n).flatten, x < t.fence) ∧
      ∃ z, 0 < z ∧ hole t.pool A z (j+1) := by
  obtain ⟨n,hn,hs⟩ := s.frequent j
  let c := after s.fence (r n).flatten
  have hc : s.fence < c := after_ge _ _
  have hx : 0 < factor p j :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) hp) (Nat.succ_pos _)) (Nat.succ_pos _)
  obtain ⟨i,hi⟩ := simultaneous hA hk s.frequent c (Nat.succ_pos j) hx
  let X := s.pool \ erased A c (j+1) i
  have hf : often fun n => keep p (j+1) (r n) X := by
    intro N
    obtain ⟨d,hd,h1,h2⟩ := hi N
    exact ⟨d,hd,keep_step h1 h2⟩
  let t : Stage r A p (j+1) := ⟨X,fun _ h => s.sub h.1,hf,c⟩
  refine ⟨t,fun _ h => h.1,hc.le,?_,⟨n,hn,hs,fun _ h => after_gt h s.fence⟩,
    c+i*(j+1),by omega,?_⟩
  · intro x hl he
    change x < c at hl
    refine ⟨he,?_⟩
    rintro ⟨y,_,hu,_⟩
    omega
  intro x hx y hy hu
  exact le_of_not_gt fun h => hx.2 ⟨y,hy,by omega,by omega⟩

theorem common_sites {X Y : Set ℕ} {w : Panel}
    (h : ∀ x ∈ w.flatten, x ∈ X ↔ x ∈ Y) (q : ℕ) :
    wins (tape X) q w ↔ wins (tape Y) q w := by
  rw [←test_iff,←test_iff]
  have hw : test (tape X) q w = test (tape Y) q w := by
    apply test_same
    intro i hi
    apply Bool.eq_iff_iff.mpr
    rw [tape_reads,tape_reads]
    exact h _ hi
  rw [hw]

theorem cut_down (hA : nullDensity A) (hp : 0 < p) (hk : ∀ n, (r n).length ≤ K)
    (ha : scores r (tape A) p) :
    ∃ B ⊆ A, scores r (tape B) (2*p) ∧ ∀ j, ∃ z, 0 < z ∧ hole B A z (j+1) := by
  have hh : often fun n => keep p 0 (r n) A := by
    intro N
    obtain ⟨n,hn,h⟩ := ha N
    exact ⟨n,hn,keep_first hp h⟩
  choose step hw using renew hA hp hk
  let S : ∀ j, Stage r A p j :=
    Nat.rec (motive := fun j => Stage r A p j) ⟨A,Set.Subset.refl _,hh,0⟩ step
  let X (j : ℕ) := (S j).pool
  let F (j : ℕ) := (S j).fence
  let B : Set ℕ := {x | ∀ j, x ∈ X j}
  have down : Antitone X := antitone_nat_of_succ_le (fun j => (hw j (S j)).1)
  have up : Monotone F := monotone_nat_of_le_succ (fun j => (hw j (S j)).2.1)
  have stable (j x : ℕ) (hx : x < F (j+1)) (h : x ∈ X j) : x ∈ B := by
    intro i
    rcases le_total i j with hi|hi
    · exact (show X j ⊆ X i from down hi) h
    induction i,hi using Nat.le_induction with
    | base => exact h
    | succ i hi ih =>
      have hh := lt_of_lt_of_le hx (up (Nat.succ_le_succ hi))
      exact (hw i (S i)).2.2.1 x hh ih
  refine ⟨B,fun _ h => (S 0).sub (h 0),?_,?_⟩
  · intro N
    obtain ⟨n,hn,he,hf⟩ := (hw N (S N)).2.2.2.1
    have hg : ∀ x ∈ (r n).flatten, x ∈ X N ↔ x ∈ B :=
      fun x hx => ⟨stable N x (hf _ hx),fun h => h N⟩
    exact ⟨n,hn,(common_sites hg _).mp (keep_last hp he)⟩
  intro j
  obtain ⟨z,hz,h⟩ := (hw j (S j)).2.2.2.2
  exact ⟨z,hz,fun x hx => h x (hx (j+1))⟩

theorem bad_holes {B : Set ℕ} (h : B ⊆ A)
    (hh : ∀ j, ∃ z, 0 < z ∧ hole B A z (j+1)) : ¬HasBoundedGaps (D_A B) := by
  rintro ⟨m,hm,hw⟩
  obtain ⟨z,hz,h1⟩ := hh m
  obtain ⟨d,hd,hl,hr⟩ := (unsigned hm).mp hw z hz
  obtain ⟨x,y,hx,hy,_,_,he⟩ := (mem_iff _ _).mp hd 0
  have := h1 x hx y (h hy) (by omega)
  omega

theorem bounded_misses (hA : nullDensity A) (hk : ∀ n, (r n).length ≤ K)
    (ha : majorityAt r (tape A)) :
    ∃ B ⊆ A, majorityAt r (tape B) ∧ ¬HasBoundedGaps (D_A B) := by
  obtain ⟨p,hp,hh⟩ := ha
  obtain ⟨B,hB,h1,h2⟩ := cut_down hA hp hk hh
  exact ⟨B,hB,⟨_,by omega,h1⟩,bad_holes hB h2⟩

end Erdos332.Quota.Law

import PatchSpectrum

namespace Erdos332.Patch
open Set
open scoped Classical
noncomputable section
set_option autoImplicit false

/-- After a reset at s all digit positions through s are suppressed. -/
def reset (Y : MatrixBits) (i : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => if Y (i,n) then n+1 else reset Y i n

theorem frozen {Y : MatrixBits} {i m n : ℕ} (hmn : m ≤ n) (h : reset Y i n < m) :
    reset Y i n = reset Y i m := by
  induction n, hmn using Nat.le_induction with
  | base => rfl
  | succ n hn ih =>
    rw [reset] at h ⊢
    split <;> rename_i hh
    · simp [hh] at h; omega
    · simp [hh] at h
      exact ih h

theorem reset_high {Y : MatrixBits} {i m n : ℕ} (h : Y (i,m) = true) (hle : m < n) :
    m < reset Y i n := by
  induction n, hle using Nat.le_induction with
  | base => simp [reset,h]
  | succ n hn ih =>
    rw [reset]
    split <;> omega

theorem calm {Y : MatrixBits} {i : ℕ} (h : ¬ frequent Y i) :
    ∃ m, ∀ n ≥ m, reset Y i n = reset Y i m := by
  unfold frequent at h
  push Not at h
  obtain ⟨m,hm⟩ := h
  refine ⟨m,fun n hn => ?_⟩
  induction n, hn using Nat.le_induction with
  | base => rfl
  | succ n hn ih => simp [reset,hm n hn,ih]

def fire (I : Set ℕ) (X : MatrixBits) (d : ℕ) : Prop :=
  (Nat.unpair d).1 ∈ I ∧ X (Nat.unpair d) = true

def floorD (u : ℕ → ℕ) (Y : MatrixBits) (d : ℕ) :=
  max (u (Nat.unpair d).1) (reset Y (Nat.unpair d).1 d)

def code (I : Set ℕ) (u : ℕ → ℕ) (X Y : MatrixBits) :=
  stack (fire I X) (floorD u Y)

def budgeted (I : Set ℕ) (u g : ℕ → ℕ) : Prop :=
  ∀ i ∈ I, ∀ n, u i ≤ n → i < g n

/-- At scale n at most g(n) different patches occur. Even arbitrarily
many resets on one track produce at most one shape on that track. -/
theorem count {I : Set ℕ} {u g : ℕ → ℕ} (h : budgeted I u g)
    (X Y : MatrixBits) (n : ℕ) : width (code I u X Y) n ≤ g n := by
  let f (i : Fin (g n)) := fan (max (u i) (reset Y i (n+1))) (n+1)
  have sub : deck (code I u X Y) n ⊆ Set.range f := by
    intro W hW
    obtain ⟨d,hf,hd,hp,he⟩ := shape hW
    unfold floorD at hp he
    have hu := h _ hf.1 n (le_trans (le_max_left _ _) hp)
    refine ⟨⟨_,hu⟩,?_⟩
    rw [he, frozen hd (by omega : reset Y (Nat.unpair d).1 d < n+1)]
  have ht := ncard_le_ncard sub (finite_range _)
  rw [← Set.image_univ] at ht
  have hn : (f '' Set.univ).ncard ≤ (Set.univ : Set (Fin (g n))).ncard := Set.ncard_image_le
    (Set.finite_univ)
  simpa [width] using le_trans ht hn

/-- An active column whose reset stream ends supplies a full subgroup. -/
theorem good {I : Set ℕ} {u : ℕ → ℕ} {X Y : MatrixBits} {i : ℕ} (hi : i ∈ I)
    (hx : frequent X i) (hy : ¬ frequent Y i) :
    ∃ q, returns (fire I X) (floorD u Y) q := by
  obtain ⟨m,hm⟩ := calm hy
  refine ⟨max (u i) (reset Y i m),fun N => ?_⟩
  obtain ⟨s,hs,hb⟩ := hx (max m N)
  have hle := Nat.right_le_pair i s
  refine ⟨Nat.pair i s,by omega,?_,?_⟩
  · simpa [fire] using (show i ∈ I ∧ X (i,s) = true from ⟨hi,hb⟩)
  · simp [floorD,hm _ (by omega : m ≤ Nat.pair i s)]

theorem extract {I : Set ℕ} {u g : ℕ → ℕ} (h : budgeted I u g)
    {X Y : MatrixBits} {q : ℕ} (hq : returns (fire I X) (floorD u Y) q) :
    ∃ i ∈ I, frequent X i ∧ ¬ frequent Y i := by
  let P (i N : ℕ) := ∃ d ≥ N, (Nat.unpair d).1 = i ∧ fire I X d ∧ floorD u Y d = q
  have claim : ∃ i < g q, ∀ N, P i N := by
    by_contra! hno
    have hh : ∀ i ∈ Set.Iio (g q), ∃ N, ¬ P i N := fun i hi => hno i hi
    choose! cut hcut using hh
    obtain ⟨N,hN⟩ := ((finite_Iio _).image cut).exists_le
    obtain ⟨d,hd,hf,hp⟩ := hq N
    have hi := h _ hf.1 q (le_trans (le_max_left _ _) hp.le)
    exact hcut _ hi ⟨d,(hN _ (mem_image_of_mem cut hi)).trans hd,rfl,hf,hp⟩
  obtain ⟨i,_,hP⟩ := claim
  obtain ⟨d,_,he,hf,_⟩ := hP 0
  refine ⟨i,he ▸ hf.1,?_,?_⟩
  · intro N
    obtain ⟨l,hl,e,hf,_⟩ := hP (Nat.pair i N)
    have hle : N ≤ (Nat.unpair l).2 := by
      by_contra! hlt
      have hh := Nat.pair_lt_pair_right i hlt
      rw [← e,Nat.pair_unpair] at hh
      rw [e] at hh
      omega
    exact ⟨_,hle,by rw [← e]; exact hf.2⟩
  · intro hy
    obtain ⟨m,hm,hb⟩ := hy q
    obtain ⟨l,hl,e,_,hp⟩ := hP (m+1)
    have hh := reset_high hb hl
    unfold floorD at hp
    rw [e] at hp
    omega

theorem signal_iff {I : Set ℕ} {u g : ℕ → ℕ} (h : budgeted I u g)
    (X Y : MatrixBits) :
    HasBoundedGaps (D_A (code I u X Y)) ↔ ∃ i ∈ I, frequent X i ∧ ¬ frequent Y i := by
  rw [code,criterion]
  exact ⟨fun ⟨_,hr⟩ => extract h hr,fun ⟨_,hi,hx,hy⟩ => good hi hx hy⟩

end
end Erdos332.Patch

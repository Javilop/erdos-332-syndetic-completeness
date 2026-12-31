import PatchSparse

/-! A finite graph can specify a class of inputs by its infinite walks.
There is at most one release per step and there may be several resets.
The size bound is exact for each path, including transient resets. -/
namespace Erdos332.Patch
open Set
open scoped Classical
noncomputable section
set_option autoImplicit false

def pathSet (emit : ℕ → Prop) (track : ℕ → ℕ) (Y : MatrixBits) :=
  stack emit fun d => reset Y (track d) d

def release (emit : ℕ → Prop) (track : ℕ → ℕ) (i : ℕ) : Prop :=
  ∀ N, ∃ d ≥ N, emit d ∧ track d = i

def clear (Y : MatrixBits) (i s : ℕ) : Prop :=
  ∀ m ≥ s, Y (i,m) = false

def gap (A : Set ℕ) (M : ℕ) : Prop :=
  ∀ z : ℤ, ∃ d ∈ D_A A, z ≤ d ∧ d < z+M

theorem path_width {emit : ℕ → Prop} {track : ℕ → ℕ} (Y : MatrixBits)
    {k : ℕ} (ht : ∀ d, emit d → track d < k) (n : ℕ) :
    width (pathSet emit track Y) n ≤ k := by
  let f (i : Fin k) := fan (reset Y i (n+1)) (n+1)
  have sub : deck (pathSet emit track Y) n ⊆ Set.range f := by
    intro W hW
    obtain ⟨d,hf,hd,hp,he⟩ := shape hW
    exact ⟨⟨track d,ht d hf⟩,by rw [he, frozen hd (Nat.lt_succ_of_le hp)]⟩
  have hh := ncard_le_ncard sub (finite_range _)
  rw [← Set.image_univ] at hh
  have hn : (f '' Set.univ).ncard ≤ (Set.univ : Set (Fin k)).ncard :=
    Set.ncard_image_le Set.finite_univ
  simpa [width] using le_trans hh hn

theorem grid_gap {A : Set ℕ} {q M : ℕ} (hl : 3^q ≤ M)
    (h : ∀ d : ℤ, (3:ℤ)^q ∣ d → d ∈ D_A A) : gap A M := by
  intro z
  let w := z + (3:ℤ)^q - 1
  have hp : (0:ℤ) < 3^q := by exact_mod_cast (Nat.pow_pos (by decide : 0 < 3) (n := q))
  have hs : (3:ℤ)^q ≤ M := by exact_mod_cast hl
  have h1 := Int.emod_nonneg w hp.ne'
  have h2 := Int.emod_lt_of_pos w hp
  have h3 := Int.emod_add_mul_ediv w ((3:ℤ)^q)
  refine ⟨w - w%((3:ℤ)^q),h _ ⟨w/((3:ℤ)^q),by omega⟩,?_,?_⟩ <;> unfold w at * <;> omega

theorem clear_eq {Y : MatrixBits} {i s : ℕ} (h : clear Y i s)
    {d : ℕ} (hd : s ≤ d) : reset Y i d = reset Y i s := by
  induction d, hd using Nat.le_induction with
  | base => rfl
  | succ n hn ih => simp [reset,h n hn,ih]

theorem reset_bound (Y : MatrixBits) (i s : ℕ) : reset Y i s ≤ s := by
  induction s with
  | zero => rfl
  | succ s ih => rw [reset]; split <;> omega

/-- Under a cap on track numbers, no test of recurring differences
appears on the right, and the original signed gap constant is retained. -/
theorem path_gap {emit : ℕ → Prop} {track : ℕ → ℕ} (Y : MatrixBits)
    {k : ℕ} (ht : ∀ d, emit d → track d < k) (M : ℕ) :
    gap (pathSet emit track Y) M ↔
      ∃ i < k, release emit track i ∧ ∃ s, clear Y i s ∧ 3^s ≤ M := by
  constructor
  · intro h
    obtain ⟨z,hz,h1,h2⟩ := h 1
    obtain ⟨q,hq,hdiv⟩ := (spectrum _ _ (by omega : z ≠ 0)).mp hz
    have hu : 3^q ≤ M := by
      have hh := Nat.le_of_dvd (Int.natAbs_pos.mpr (by omega : z ≠ 0))
        (Int.natAbs_dvd_natAbs.mpr hdiv)
      have hd : (3:ℕ)^q ≤ z.natAbs := by simpa [Int.natAbs_pow] using hh
      omega
    let P (i N : ℕ) := ∃ d ≥ N, emit d ∧ track d = i ∧ reset Y i d = q
    have ex : ∃ i < k, ∀ N, P i N := by
      by_contra! hno
      have hh : ∀ i ∈ Iio k, ∃ N, ¬ P i N := fun i hi => hno i hi
      choose! cut hcut using hh
      obtain ⟨N,hN⟩ := ((finite_Iio _).image cut).exists_le
      obtain ⟨d,hd,hf,hp⟩ := hq N
      exact hcut _ (ht d hf) ⟨d,(hN _ (mem_image_of_mem cut (ht d hf))).trans hd,hf,rfl,hp⟩
    obtain ⟨i,hi,hP⟩ := ex
    refine ⟨i,hi,?_,q,?_,hu⟩
    · intro N
      obtain ⟨d,hd,hf,he,_⟩ := hP N
      exact ⟨d,hd,hf,he⟩
    · intro m hm
      obtain ⟨d,hd,_,_,hp⟩ := hP (m+1)
      cases he : Y (i,m) with
      | false => rfl
      | true => have := reset_high he hd; omega
  · rintro ⟨i,_,hf,s,hs,hb⟩
    have hr : returns emit (fun d => reset Y (track d) d) (reset Y i s) := by
      intro N
      obtain ⟨d,hd,he,hh⟩ := hf (max N s)
      refine ⟨d,by omega,he,?_⟩
      change reset Y (track d) d = _
      rw [hh]
      exact clear_eq hs (by omega)
    exact grid_gap ((Nat.pow_le_pow_right (by decide) (reset_bound Y i s)).trans hb)
      (fun _ hz => reach hr hz)

end
end Erdos332.Patch

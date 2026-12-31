import PatchQuotas

/-!
Prescribe the forbidden recurring distances. A single exceptional
island at each such distance can be placed arbitrarily far out.
-/
namespace Erdos332.Patch
open Set
open scoped Classical
noncomputable section
set_option autoImplicit false

def pad (b : ℕ → ℕ) (i : ℕ) := b (Erdos332.width i)

def installed (T : Set ℕ) (i : ℕ) : Prop :=
  (loc i).1 = 0 ∧ mulIdx i ≤ (loc i).2 ∧
  (Erdos332.width i ∈ T → (loc i).2 = mulIdx i)

def islands (T : Set ℕ) (b : ℕ → ℕ) :=
  {a : ℕ | ∃ i, installed T i ∧ slot (pad b) i a}

theorem put_pair {T : Set ℕ} (b : ℕ → ℕ) {d N : ℕ} (hd : 0 < d)
    (h : d ∈ T → N ≤ b d) :
    ∃ a ≥ N, a ∈ islands T b ∧ a+d ∈ islands T b := by
  let r := d-1
  let n := if d ∈ T then r else max r N
  let i := encode 0 n r
  have he : Erdos332.width i = d := by
    simp [Erdos332.width,i,r]
    omega
  have hi : installed T i := by
    unfold installed
    rw [he]
    simp only [i,loc_encode,mul_encode]
    exact ⟨trivial,by unfold n; split <;> omega,fun he => by simp [n,he]⟩
  have hn : N ≤ start (pad b) i := by
    by_cases ht : d ∈ T
    · have hp := (start_ge (pad b) i).2
      unfold pad at hp
      rw [he] at hp
      exact (h ht).trans hp
    have nl : N ≤ n := by simp [n,ht]
    have ni : n ≤ i := le_trans (Nat.right_le_pair 0 n) (Nat.left_le_pair _ _)
    exact (nl.trans ni).trans (start_ge _ i).1
  refine ⟨_,hn,⟨i,hi,Or.inl rfl⟩,i,hi,Or.inr ?_⟩
  rw [he]

theorem avoids {T : Set ℕ} (b : ℕ → ℕ) {d : ℕ} (hd : 0 < d) (ht : d ∈ T) :
    (d:ℤ) ∉ D_A (islands T b) := by
  let K := encode 0 (d-1) (d-1) + 1 + d
  intro h
  obtain ⟨a,c,⟨i,hg,hi⟩,⟨j,_,hj⟩,h1,h2,he⟩ :=
    (mem_iff _ _).mp h (start (pad b) K)
  have ih := high_index hi h1
  have jh := high_index hj h2
  rcases lt_trichotomy i j with hij|hij|hij
  · have := Erdos332.separate hij hi hj
    omega
  · subst j
    have hw : Erdos332.width i = d := by unfold slot at hi hj; omega
    obtain ⟨hl,_,hr⟩ := hg
    have hu := hr (by rwa [hw])
    unfold Erdos332.width at hw
    rw [hl] at hw
    simp only [pow_zero,one_mul] at hw
    have eq := enc_loc i
    rw [hl,hu,show mulIdx i = d-1 by omega] at eq
    unfold K at ih
    omega
  have := Erdos332.separate hij hj hi
  unfold K at jh
  omega

theorem islands_zero (T : Set ℕ) (b : ℕ → ℕ) : BanachZero (islands T b) := by
  let B := ones (output (pad b) fun _ => true)
  have sub : islands T b ⊆ B := by
    rintro a ⟨i,h,hs⟩
    exact mem_out.mpr ⟨i,hs,h.2.1,rfl⟩
  intro K
  obtain ⟨L,hL⟩ := output_banachZero (pad b) (fun _ => true) K
  refine ⟨L,fun N hN z => ?_⟩
  have he : islands T b ∩ Ico z (z+N) ⊆ B ∩ Ico z (z+N) := fun _ h => ⟨sub h.1,h.2⟩
  exact (Nat.mul_le_mul_left K
    (ncard_le_ncard he ((finite_Ico _ _).subset inter_subset_right))).trans (hL N hN z)

end
end Erdos332.Patch

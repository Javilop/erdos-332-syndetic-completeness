import WallValue

/-! A common set of two-point tests realizes every optimal bound from b to 2b-1. -/
namespace Erdos332.Probe
open Set Erdos332.Patch
open scoped Classical
noncomputable section
set_option autoImplicit false

def ladder (b q : ℕ) : Set (Set ℕ) :=
  {F | (∃ x d : ℕ, 2*b-1 ≤ d ∧ F = {x,x+d}) ∨
       ∃ x n : ℕ, 0 < n ∧ n < q ∧ F = {x,x+n,x+n+(q-1)}}

theorem ladder_finite {b q : ℕ} (hb : 0 < b) : finiteTests (ladder b q) := by
  rintro F (⟨x,d,hd,rfl⟩|⟨x,n,hn,hq,rfl⟩)
  · have hf : ({x,x+d} : Set ℕ).Finite := by simp
    exact ⟨hf,(one_lt_ncard hf).mpr ⟨x,by simp,x+d,by simp,by omega⟩⟩
  · have hf : ({x,x+n,x+n+(q-1)} : Set ℕ).Finite := by simp
    exact ⟨hf,(one_lt_ncard hf).mpr ⟨x,by simp,x+n,by simp,by omega⟩⟩

theorem ladder_pairs {b q d : ℕ} (hb : 0 < b) :
    latePair (ladder b q) d ↔ 2*b-1 ≤ d := by
  constructor
  · rintro ⟨hd,h⟩
    obtain ⟨a,_,hf⟩ := h 0
    rcases hf with ⟨x,e,he,hf⟩|⟨x,n,hn,hq,hf⟩
    · have h1 : x ∈ ({a,a+d}: Set ℕ) := by rw [hf]; simp
      have h2 : x+e ∈ ({a,a+d}: Set ℕ) := by rw [hf]; simp
      simp only [mem_insert_iff,mem_singleton_iff] at h1 h2
      omega
    · have h1 : x ∈ ({a,a+d}: Set ℕ) := by rw [hf]; simp
      have h2 : x+n ∈ ({a,a+d}: Set ℕ) := by rw [hf]; simp
      have h3 : x+n+(q-1) ∈ ({a,a+d}: Set ℕ) := by rw [hf]; simp
      simp only [mem_insert_iff,mem_singleton_iff] at h1 h2 h3
      omega
  · intro hd
    exact ⟨by omega,fun N => ⟨N+1,by omega,Or.inl ⟨N+1,d,hd,rfl⟩⟩⟩

theorem ladder_threshold {b q k : ℕ} (hb : 0 < b) :
    pairCheck (ladder b q) k ↔ b ≤ k := by
  constructor
  · intro h
    obtain ⟨d,hd,hp⟩ := h k le_rfl
    have hh := (ladder_pairs hb).mp hp
    have := hd.2
    omega
  · intro hk n hn
    exact ⟨n+k-1,mem_Ico.mpr (by omega),(ladder_pairs hb).mpr (by omega)⟩

theorem ladder_pass {b q : ℕ} (hb : 0 < b) (h1 : b ≤ q) :
    certificate (ladder b q) q := by
  intro n hn
  by_cases hh : 2*b-1 ≤ n+q-1
  · refine ⟨n+q-1,?_⟩
    intro N
    let a := N+1
    let d := n+q-1
    refine ⟨{a,a+d},Or.inl ⟨a,d,hh,rfl⟩,a,by simp,a+d,by simp,?_,?_,?_,?_,?_⟩
    · unfold d; omega
    · omega
    · unfold a; omega
    · intro z hz
      simp only [mem_insert_iff,mem_singleton_iff] at hz
      omega
    · intro x hx y hy l
      simp only [mem_insert_iff,mem_singleton_iff] at hx hy
      rw [mem_Ico]
      unfold d at *
      omega
  · have hs : n < q := by omega
    refine ⟨n+(q-1),?_⟩
    intro N
    let a := N+1
    refine ⟨{a,a+n,a+n+(q-1)},Or.inr ⟨a,n,hn,hs,rfl⟩,a,by simp,a+n+(q-1),by simp,
      by omega,by omega,by unfold a; omega,?_,?_⟩
    · intro z hz
      simp only [mem_insert_iff,mem_singleton_iff] at hz
      omega
    · intro x hx y hy l
      simp only [mem_insert_iff,mem_singleton_iff] at hx hy
      rw [mem_Ico]
      omega

theorem ladder_miss {b q k : ℕ} (hq : q ≤ 2*b-1) (hk : k < q) :
    ¬certificate (ladder b q) k := by
  intro h
  obtain ⟨_,hs⟩ := h 1 (by decide)
  obtain ⟨F,hF,_,_,_,_,_,_,_,_,ht⟩ := hs 0
  rcases hF with ⟨x,d,hd,rfl⟩|⟨x,n,hn,_,rfl⟩
  · have hh := (ht x (by simp) (x+d) (by simp) (by omega)).2
    omega
  · have hh := (ht x (by simp) (x+n+(q-1)) (by simp) (by omega)).2
    omega

theorem all_values {b q : ℕ} (hb : 0 < b) (h1 : b ≤ q) (h2 : q ≤ 2*b-1) :
    (∀ d, latePair (ladder b q) d ↔ 2*b-1 ≤ d) ∧
    (∀ k, pairCheck (ladder b q) k ↔ b ≤ k) ∧
    (∀ A, two A (ladder b q) → bound q A) ∧
      ∃ A, two A (ladder b q) ∧ BanachZero A ∧ bound q A ∧ ∀ k < q, ¬bound k A := by
  have hh := certifies (ladder_pass hb h1)
  obtain ⟨A,h,hz,hn⟩ := certificate_counter (ladder_finite hb)
    (ladder_miss h2 (show q-1 < q by omega))
  refine ⟨fun _ => ladder_pairs hb,fun _ => ladder_threshold hb,hh,A,h,hz,hh A h,?_⟩
  intro k hk hk'
  apply hn
  intro z
  obtain ⟨d,hd,hlo,hhi⟩ := hk' z
  exact ⟨d,hd,hlo,by omega⟩

end
end Erdos332.Probe

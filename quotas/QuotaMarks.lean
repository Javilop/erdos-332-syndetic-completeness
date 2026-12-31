import QuotaMachine

/-! Exactly three entries in each successive quartet. -/
namespace Erdos332.Quota
open Finset
open scoped Classical
set_option autoImplicit false

def retain (e : ℕ → ℕ) (T : Set ℕ) : Set ℕ :=
  {i | (i%4 = 1 → leftLabel e (i/4) ∉ T) ∧ (i%4 = 3 → leftLabel e (i/4) ∈ T)}

def traceSet (e : ℕ → ℕ) (T : Set ℕ) := e '' retain e T

theorem hits_succ (B : Set ℕ) (j : ℕ) :
    hits B (j+1) = hits B j + if j ∈ B then 1 else 0 := by
  rw [hits_split B (Nat.le_succ j)]
  have he : Ico j (j+1) = {j} := by
    ext x
    simp only [mem_Ico,mem_singleton]
    omega
  by_cases hj : j ∈ B
  · have h : ({j} : Finset ℕ).filter (· ∈ B) = {j} := by
      ext i
      simp only [mem_filter,mem_singleton]
      exact ⟨And.left,fun hh => ⟨hh,hh.symm ▸ hj⟩⟩
    rw [he,h,card_singleton,ite_eq_left hj]
  simp [he,hj]

theorem even_in (e : ℕ → ℕ) (T : Set ℕ) (j : ℕ) : 2*j ∈ retain e T := by
  simp [retain,show 2*j%4 ≠ 1 by omega,show 2*j%4 ≠ 3 by omega]

theorem first_odd (e : ℕ → ℕ) (T : Set ℕ) (j : ℕ) :
    4*j+1 ∈ retain e T ↔ leftLabel e j ∉ T := by
  simp [retain,show (4*j+1)%4 = 1 by omega,show (4*j+1)/4 = j by omega]

theorem second_odd (e : ℕ → ℕ) (T : Set ℕ) (j : ℕ) :
    4*j+3 ∈ retain e T ↔ leftLabel e j ∈ T := by
  simp [retain,show (4*j+3)%4 = 3 by omega,show (4*j+3)/4 = j by omega]

theorem retained (e : ℕ → ℕ) (T : Set ℕ) (j : ℕ) :
    hits (retain e T) (4*j) = 3*j := by
  induction j with
  | zero => simp [hits]
  | succ j ih =>
    have h0 : 4*j ∈ retain e T := by
      rw [show 4*j = 2*(2*j) by omega]
      exact even_in _ _ _
    have h2 : 4*j+2 ∈ retain e T := by
      rw [show 4*j+2 = 2*(2*j+1) by omega]
      exact even_in _ _ _
    rw [show 4*(j+1) = 4*j+3+1 by omega,hits_succ,show 4*j+3 = 4*j+2+1 by omega,
      hits_succ,show 4*j+2 = 4*j+1+1 by omega,hits_succ,hits_succ,ih]
    by_cases h : leftLabel e j ∈ T
    · have h1 : 4*j+1 ∉ retain e T := fun ha => (first_odd _ _ _).mp ha h
      have h3 := (second_odd e T j).mpr h
      rw [ite_eq_left h0,ite_eq_right h1,ite_eq_left h2,ite_eq_left h3]
      omega
    have h1 := (first_odd e T j).mpr h
    have h3 : 4*j+3 ∉ retain e T := fun ha => h ((second_odd _ _ _).mp ha)
    rw [ite_eq_left h0,ite_eq_left h1,ite_eq_left h2,ite_eq_right h3]
    omega

variable {e : ℕ → ℕ} {G : Graph} {A T : Set ℕ}

theorem readings (he : StrictMono e) (T : Set ℕ) :
    (∀ n, hits (e ⁻¹' traceSet e T) (4*n) = 3*n) ∧ majority e (traceSet e T) := by
  have eq : e ⁻¹' traceSet e T = retain e T := Set.preimage_image_eq _ he.injective
  refine ⟨by rw [eq]; exact retained e T,4,by decide,24,?_⟩
  intro n hn
  rw [eq]
  have h := hits_mono (retain e T) (show 4*(n/4) ≤ n by omega)
  rw [retained] at h
  omega

theorem keep_label (he : emitter e G) (ht : independent G T) (i : ℕ)
    (hi : 2*i+1 ∈ retain e T) : inside e i ∉ T := by
  let j := i/2
  rcases (show i = 2*j ∨ i = 2*j+1 by unfold j; omega) with hh|hh
  · rw [hh,show 2*(2*j)+1 = 4*j+1 by omega] at hi
    rw [hh]
    exact (first_odd _ _ _).mp hi
  rw [hh,show 2*(2*j+1)+1 = 4*j+3 by omega] at hi
  rw [hh]
  exact ht _ _ (he.labels j) ((second_odd _ _ _).mp hi)

end Erdos332.Quota

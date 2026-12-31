import QuotaGrid

/-! Half capacity is exactly the threshold for all strict lower majorities. -/
namespace Erdos332.Quota
open Finset
open scoped Classical
set_option autoImplicit false

def majority (e : ℕ → ℕ) (A : Set ℕ) : Prop :=
  ∃ p : ℕ, 0 < p ∧ ∃ N, ∀ n ≥ N, (p+1)*n ≤ p*(2*hits (e ⁻¹' A) n)

def halfTest (e : ℕ → ℕ) (m : ℕ) : Prop :=
  ∀ z : ℕ, 0 < z → ∀ k N : ℕ, ∃ n ≥ N,
    ∀ I ⊆ range n, free e (Set.Ico z (z+m)) (z+m) I → k*(2*I.card) ≤ (k+1)*n

def quota (p n : ℕ) := (p+1)*n / (2*p)

variable {e : ℕ → ℕ} {m p : ℕ} {A : Set ℕ}

theorem quota_bound {n b : ℕ} (h : (p+1)*n ≤ p*(2*b)) :
    quota p n ≤ b := by
  apply Nat.div_le_of_le_mul
  nlinarith only [h]

theorem margin (hp : 0 < p) {n b : ℕ} (hn : 8*p ≤ n)
    (h : 8*p*quota p n ≤ 8*p*b+n) : (2*p+1)*n ≤ 2*p*(2*b) := by
  have hx : (p+1)*n < (quota p n+1)*(2*p) :=
    (Nat.div_lt_iff_lt_mul (by omega : 0 < 2*p)).mp (Nat.lt_succ_self _)
  nlinarith only [h,hx,hn]

theorem quota_iff (e : ℕ → ℕ) (A : Set ℕ) :
    majority e A ↔ ∃ p, 0 < p ∧ meets e (quota p) A := by
  constructor
  · rintro ⟨p,hp,N,h⟩
    exact ⟨p,hp,fun k _ => ⟨N,fun n hn =>
      le_trans (Nat.mul_le_mul_left k (quota_bound (p := p) (h n hn))) (Nat.le_add_right _ _)⟩⟩
  rintro ⟨p,hp,h⟩
  obtain ⟨N,hN⟩ := h (8*p) (by omega)
  exact ⟨2*p,by omega,N+8*p,fun n hn => margin hp (by omega) (hN n (by omega))⟩

theorem cap_implies (hh : halfTest e m) (hp : 0 < p) :
    passesAt e (quota p) m := by
  intro z hz h
  obtain ⟨N,hN⟩ := h (z+m) (8*p) (by omega)
  obtain ⟨n,hn,hu⟩ := hh z hz (8*p) (N+8*p)
  obtain ⟨I,hI,hf,hq⟩ := hN n (by omega)
  have hlo := margin hp (show 8*p ≤ n by omega) hq
  have hhi := hu I hI hf
  nlinarith only [hlo,hhi,hp,hn,Nat.zero_le N]

theorem cap_needed (h : ∀ p : ℕ, 0 < p → passesAt e (quota p) m) : halfTest e m := by
  intro z hz k N
  by_contra hn
  push Not at hn
  have hk : 0 < k := by
    obtain ⟨I,_,_,hh⟩ := hn N le_rfl
    by_contra hk
    simp [show k = 0 by omega] at hh
  apply h k hk z hz
  intro r t _
  refine ⟨N,fun n hn' => ?_⟩
  obtain ⟨I,hI,hf,hh⟩ := hn n hn'
  refine ⟨I,hI,?_,le_trans (Nat.mul_le_mul_left _ (quota_bound (p := k) hh.le)) (Nat.le_add_right _ _)⟩
  intro i hi j hj hij _ hr
  exact hf i hi j hj hij hr.2.le hr

theorem cap_equivalence (he : StrictMono e) (hm : 0 < m) :
    halfTest e m ↔ ∀ A : Set ℕ, majority e A → exactWidth A m := by
  constructor
  · intro hh A ha
    obtain ⟨p,hp,h⟩ := (quota_iff e A).mp ha
    exact (fixed_classification he _ hm).mp (cap_implies hh hp) A h
  intro h
  apply cap_needed
  intro p hp
  apply (fixed_classification he _ hm).mpr
  exact fun A ha => h A ((quota_iff e A).mpr ⟨p,hp,ha⟩)

end Erdos332.Quota

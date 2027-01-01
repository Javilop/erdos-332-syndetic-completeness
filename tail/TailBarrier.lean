import TailLattices

namespace Erdos332.Quota.Law.Fixed.Inspection.Tail
set_option autoImplicit false

/-! The three-level barrier already applies to ruling out
asymptotically isolated inputs while accepting all fixed steps. -/

variable {x : MatrixBits} {i a b : ℕ}

theorem band_top (ha : lattice i a) (hb : lattice i b) (hlt : a < b) :
    a + ((Nat.unpair i).1+1) ≤ b := by
  obtain ⟨p,_,rfl⟩ := ha
  obtain ⟨q,_,rfl⟩ := hb
  have hp : p < q := by
    by_contra! h
    have := Nat.mul_le_mul_left ((Nat.unpair i).1+1) h
    omega
  have := Nat.mul_le_mul_left ((Nat.unpair i).1+1) (show p+1 ≤ q from hp)
  rw [Nat.mul_succ] at this
  omega

theorem band_after (ha : lattice i a) {v : ℕ} (h : anchor v ≤ a) : v ≤ i := by
  by_contra! hn
  have := band_gap hn ha (show lattice v (anchor v) from ⟨0,by omega,by simp⟩)
  omega

def isolated (A : Set ℕ) :=
  ∀ c, ∃ t, ∀ a ∈ A, ∀ b ∈ A, t ≤ a → a < b → a+c < b

theorem divergent (h : x ∉ S₃) : isolated (family x) := by
  intro c
  have caps (m : ℕ) : ∃ t, ∀ n ≥ t, x (m,n) ≠ true := by
    by_contra! hn
    exact h ⟨m,hn⟩
  choose v hv using caps
  obtain ⟨u,hu⟩ := (((Set.finite_Iic c).image (fun m => Nat.pair m (v m)))).bddAbove
  refine ⟨anchor (u+c+1),?_⟩
  rintro a ⟨i,hi,hx⟩ b ⟨j,hj,_⟩ ha hab
  have hh := band_after hi ha
  rcases lt_trichotomy i j with ht|ht|ht
  · have := band_gap ht hi hj;omega
  · subst j
    have hl := band_top hi hj hab
    by_contra! hle
    have hm : (Nat.unpair i).1 ≤ c := by omega
    have hn : (Nat.unpair i).2 < v (Nat.unpair i).1 := by
      by_contra! hne
      exact hv _ _ hne hx
    have h1 := Nat.pair_lt_pair_right (Nat.unpair i).1 hn
    have h2 : Nat.pair (Nat.unpair i).1 (v (Nat.unpair i).1) ≤ u :=
      hu ⟨_,hm,rfl⟩
    rw [Nat.pair_unpair] at h1
    omega
  have := band_gap ht hj hi
  omega

theorem isolated_bad {A : Set ℕ} (h : isolated A) : ¬ HasBoundedGaps (D_A A) := by
  rintro ⟨m,_,hw⟩
  obtain ⟨d,hd,h1,h2⟩ := hw 1
  obtain ⟨t,ht⟩ := h m
  obtain ⟨a,b,ha,hb,_,h3,h4⟩ := (mem_iff ..).mp hd t
  have := ht b hb a ha h3 (by omega)
  omega

def hard (P : Set Tape) :=
  ∀ U : Set Tape, SigmaThree U → ∃ f : Tape → Tape, Continuous f ∧ f ⁻¹' P = U

theorem separator (P : Set Tape)
    (yes : ∀ a, runs (points a) → a ∈ P)
    (no : ∀ a, isolated (points a) → a ∉ P) : hard P ∧ ¬PiThree P := by
  have hh : hard P := by
    intro U hu
    obtain ⟨f,hf,he⟩ := Erdos332.universal hu (fun _ => 0)
    refine ⟨(fun x => tape (family x)) ∘ f, continuous_family.comp hf, ?_⟩
    ext a
    change tape (family (f a)) ∈ P ↔ a ∈ U
    rw [← (he a).1]
    constructor
    · intro h
      by_contra hn
      exact no _ (by rw [points_tape]; exact divergent hn) h
    intro h
    apply yes
    rw [points_tape]
    exact fixed_step h
  refine ⟨hh,fun hp => ?_⟩
  obtain ⟨U,hu,hnot⟩ := strict
  obtain ⟨f,hf,he⟩ := hh _ hu
  exact hnot (he ▸ pi_pullback hp hf)

theorem lifted_complete :
    SigmaThree {a | lifted (points a)} ∧ hard {a | lifted (points a)} ∧
      ¬PiThree {a | lifted (points a)} :=
  ⟨lifted_upper,separator _ (fun _ h => all_positive (runs_positive h))
    (fun _ h hh => isolated_bad h (lift_sound hh))⟩

end Erdos332.Quota.Law.Fixed.Inspection.Tail

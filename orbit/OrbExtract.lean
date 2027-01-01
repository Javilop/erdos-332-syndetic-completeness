import OrbWord
namespace Erdos332.Orbit
open scoped Classical
set_option autoImplicit false

def width (A : Set ℕ) (m : ℕ) : Prop :=
  ∀ t : ℤ, ∃ d ∈ D_A A, t ≤ d ∧ d < t + (m : ℤ)

variable {A : Set ℕ} {m : ℕ}

theorem core_demand (h : ℕ) (hw : width A m) :
    demand (inside (readAt (bit A) h) edge) front m := by
  let s := readAt (bit A) h
  obtain ⟨k,hk⟩ := eventually_core s
  intro t
  obtain ⟨d,hd,hl,hr⟩ := hw (t : ℤ)
  obtain ⟨x,y,hx,hy,hX,hY,he⟩ := (mem_iff A d).mp hd k
  refine ⟨d.toNat,by omega,by omega,⟨s y,hk y hY⟩,⟨s x,hk x hX⟩,
    bit_true.mpr hy,bit_true.mpr hx,?_⟩
  apply internal hk (word_path (bit A) h) hY rfl
  rw [show y+d.toNat=x by omega]

/-- One circle per scale, before the width is specified. Its dictionary agrees
    exactly with the recurrent dictionary. Our final test only asks for inclusion
    in the (usually larger) ordinary dictionary. -/
theorem extract (A : Set ℕ) (h : ℕ) :
    ∃ p, 0 < p ∧ p ≤ limitPeriod (Fintype.card (Core (readAt (bit A) h))) ∧
      ∃ u : Tape, repeats u p ∧
        (∀ w : Word h, (∃ i, readAt u h i = w) ↔ recurrent (readAt (bit A) h) w) ∧
        ∀ m, width A m → covers u p m := by
  let s := readAt (bit A) h
  obtain ⟨k,hk⟩ := eventually_core s
  let _ : Nonempty (Core s) := ⟨⟨s k,hk k le_rfl⟩⟩
  obtain ⟨r,hr,hq,z,hz⟩ := universal_cycle (core_connected (word_path (bit A) h))
  exact ⟨r+r,by omega,hq,front ∘ z,fun i => congrArg front (hz.1 i),
    exact_dictionary hz,fun m hw => (hz.equates hr front m).mp (core_demand h hw)⟩

def feasible (a : Tape) (h m : ℕ) : Prop :=
  ∃ p, 0 < p ∧ p ≤ limitPeriod (2^(h+1)) ∧ ∃ u : Tape,
    repeats u p ∧ legal a u h ∧ covers u p m

theorem feasible.of_width (hw : width A m) (h : ℕ) : feasible (bit A) h m := by
  obtain ⟨p,hp,hq,u,hu,he,hc⟩ := extract A h
  refine ⟨p,hp,hq.trans (limit_mono (word_bound _ _)),u,hu,?_,hc m hw⟩
  intro i
  obtain ⟨j,_,hj⟩ := (he _).mp ⟨i,rfl⟩ 0
  exact ⟨j,hj.symm⟩

end Erdos332.Orbit

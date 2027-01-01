import OrbFinite
namespace Erdos332.Orbit
open scoped Classical
set_option autoImplicit false

variable {a u v : Tape} {h H p m : ℕ}

theorem legal.trans (ha : legal a u h) (hu : legal u v h) : legal a v h := by
  intro j
  obtain ⟨i,hi⟩ := hu j
  obtain ⟨k,hk⟩ := ha i
  exact ⟨k,hi.trans hk⟩

theorem legal.shrink (ha : legal a u H) (hle : h ≤ H) : legal a u h := by
  intro j
  obtain ⟨i,hi⟩ := ha j
  exact ⟨i,funext fun k => congrFun hi ⟨k.val,by omega⟩⟩

theorem periodic_width (hp : 0 < p) (hu : repeats u p) (hc : covers u p m) :
    width {i : ℕ | u i = true} m := by
  apply of_cofinal
  intro H
  refine ⟨H,le_rfl,p,hp,u,hu,?_,hc⟩
  have he : bit {i : ℕ | u i = true} = u := by
    funext j
    simp [bit]
  rw [he]
  exact fun j => ⟨j,rfl⟩

/-- At each fixed scale the polynomial cap costs no loss of width. -/
theorem remove_cap : test a h m ↔
    ∃ p, 0 < p ∧ ∃ u : Tape, repeats u p ∧ legal a u h ∧ covers u p m := by
  constructor
  · intro ht
    obtain ⟨p,hp,_,u,hu,hl,hc⟩ := test_iff.mp ht
    exact ⟨p,hp,u,hu,hl,hc⟩
  rintro ⟨p,hp,u,hu,hl,hc⟩
  have hf := feasible.of_width (periodic_width hp hu hc) h
  have he : bit {i : ℕ | u i = true} = u := by
    funext j
    simp [bit]
  rw [he] at hf
  obtain ⟨p',hp',hq',v,hv,hl',hc'⟩ := hf
  exact test_iff.mpr ⟨p',hp',hq',v,hv,hl.trans hl',hc'⟩

theorem test.shrink (ht : test a H m) (hle : h ≤ H) : test a h m := by
  obtain ⟨p,hp,u,hu,hl,hc⟩ := remove_cap.mp ht
  exact remove_cap.mpr ⟨p,hp,u,hu,hl.shrink hle,hc⟩

theorem test.widen {n : ℕ} (ht : test a h m) (hle : m ≤ n) : test a h n := by
  obtain ⟨p,hp,u,hu,hl,hc⟩ := remove_cap.mp ht
  refine remove_cap.mpr ⟨p,hp,u,hu,hl,?_⟩
  intro j hj
  obtain ⟨d,h1,h2,h3⟩ := hc j hj
  exact ⟨d,h1,by omega,h3⟩

theorem sharp (A : Set ℕ) (m : ℕ) :
    (∀ h, test (bit A) h m) ↔ width A m := by
  constructor
  · intro ha
    exact of_cofinal fun h => ⟨h,le_rfl,remove_cap.mp (ha h)⟩
  exact fun hw h => test_iff.mpr (feasible.of_width hw h)

end Erdos332.Orbit

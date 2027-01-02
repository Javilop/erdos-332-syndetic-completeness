import ReturnWindows

/-! Exact spectra and the least width for the single-observation model.
This calculation is separate from the direct two-list argument. -/
namespace Erdos332.Returns
open Set Interlock
set_option autoImplicit false

variable {S T : Set ℕ} {E : Set ℤ} {d : ℤ}

theorem Across.embed (a : Across S T d) (h : ℕ) :
    d ∈ D_A (Overlay S T h) ∧ d-h ∈ D_A (Overlay S T h) ∧
    -d+h ∈ D_A (Overlay S T h) ∧ (h:ℤ) ∈ D_A (Overlay S T h) ∧
    -(h:ℤ) ∈ D_A (Overlay S T h) ∧ 0 ∈ D_A (Overlay S T h) := by
  simp only [mem_iff]
  repeat' apply And.intro
  all_goals
    intro N
    obtain ⟨p,hp,t,ht,l,u,eq⟩ := a N
    have m : p ∈ Overlay S T h := Or.inl ⟨p,hp,Or.inl rfl⟩
    have n : p+h ∈ Overlay S T h := Or.inl ⟨p,hp,Or.inr rfl⟩
    have r : t ∈ Overlay S T h := Or.inr ht
  · exact ⟨t,p,r,m,u,l,eq⟩
  · exact ⟨t,p+h,r,n,u,by omega,by omega⟩
  · exact ⟨p+h,t,n,r,by omega,u,by omega⟩
  · exact ⟨p+h,p,n,m,by omega,l,by omega⟩
  · exact ⟨p,p+h,m,n,l,by omega,by omega⟩
  · exact ⟨p,p,m,m,l,l,by omega⟩

theorem spectrum (s : Far S) (t : Far T) (p : Profile S T E) (r : Reflected E)
    (e : E.Nonempty) (h : ℕ) (d : ℤ) :
    d ∈ D_A (Overlay S T h) ↔
      d=0 ∨ d=h ∨ d= -(h:ℤ) ∨ d ∈ E ∨ d+h ∈ E ∨ d-h ∈ E := by
  constructor
  · intro v
    rcases support s t v with g|g|g|g|g|g|g
    · exact Or.inl g
    · exact Or.inr (Or.inl g)
    · exact Or.inr (Or.inr (Or.inl g))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ((p d).mp g))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ((p _).mp g)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ((r d).mpr ((p _).mp g)))))
    · rw [show -d+h = -(d-h) by omega] at g
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ((r _).mpr ((p _).mp g))))))
  · obtain ⟨z,hz⟩ := e
    obtain ⟨_,_,_,plus,minus,zero⟩ := ((p z).mpr hz).embed h
    rintro (rfl|rfl|rfl|g|g|g)
    · exact zero
    · exact plus
    · exact minus
    · exact (((p _).mpr g).embed h).1
    · simpa using (((p _).mpr g).embed h).2.1
    · have a := (((p _).mpr ((r _).mp g)).embed h).2.2.1
      rwa [show - -(d-h)+h=d by omega] at a

variable {q : ℕ → ℕ} {ρ : ℕ → ℝ} {a b : ℝ}

theorem Profile.width (p : Profile S T (Arc a)) (ha : Band a) (h : ℕ) :
    Width (Overlay S T h) 47 := by
  intro z
  obtain ⟨d,v,l,u⟩ := forty_seven ha z
  exact ⟨d,(((p _).mpr v).embed h).1,l,by omega⟩

theorem Profile.sharp (p : Profile S T (Arc a)) (s : Far S) (t : Far T)
    (ha : Band a) (hits : Visits a) (w : ℕ) :
    Width (Overlay S T 0) w ↔ 47 ≤ w := by
  constructor
  · intro h
    obtain ⟨n,l,f⟩ := forty_six ha hits 24
    obtain ⟨d,v,u,g⟩ := h ((n:ℤ)-23)
    have ne : (Arc a).Nonempty := by
      obtain ⟨r,b,_⟩ := forty_seven ha 1
      exact ⟨r,b⟩
    have inside : d ∈ Arc a := by
      have z := (spectrum s t p (reflected a) ne 0 d).mp v
      simp only [Nat.cast_zero, neg_zero, add_zero, sub_zero, or_self] at z
      rcases z with k|k|k|k
      · omega
      · omega
      · omega
      exact k
    have := f d inside
    omega
  · intro l z
    obtain ⟨d,v,u,g⟩ := p.width ha 0 z
    exact ⟨d,v,u,by omega⟩

end Erdos332.Returns

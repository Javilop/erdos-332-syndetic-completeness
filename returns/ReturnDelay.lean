import ReturnOrbit

/-! Exact delay criterion in terms of open cuts in the phase word.
The two alternatives in a cut are realized by opposite orientations. -/
namespace Erdos332.Returns
open Set Interlock Filter
set_option autoImplicit false

def Profile (S T : Set ℕ) (E : Set ℤ) := ∀ d : ℤ, Across S T d ↔ d ∈ E
def Reflected (E : Set ℤ) := ∀ d : ℤ, d ∈ E ↔ -d ∈ E
def Delay (E : Set ℤ) (h : ℕ) : Prop :=
  ∀ᶠ r : ℕ in atTop, ∃ d ∈ E, (r:ℤ) < d+h ∧ d ≤ (r:ℤ)+h

variable {S T : Set ℕ} {h r : ℕ} {E : Set ℤ}

theorem finite_choice (g : ∀ N, Channel S T h r N) :
    ∃ d ∈ Icc ((r:ℤ)+1-h) ((r:ℤ)+h), Across S T d ∨ Across S T (-d) := by
  by_contra! no
  have vanish (d : ℤ) (a : ¬Across S T d) :
      ∀ᶠ N in atTop, ∀ p ∈ S, ∀ t ∈ T, N ≤ p → N ≤ t → (t:ℤ)-p ≠ d := by
    unfold Across at a
    push Not at a
    obtain ⟨N,v⟩ := a
    filter_upwards [eventually_ge_atTop N] with n l
    exact fun p hp t ht pn tn => v p hp t ht (l.trans pn) (l.trans tn)
  have both : ∀ᶠ N in atTop, ∀ d ∈ Icc ((r:ℤ)+1-h) ((r:ℤ)+h),
      ∀ p ∈ S, ∀ t ∈ T, N ≤ p → N ≤ t → (t:ℤ)-p ≠ d ∧ (t:ℤ)-p ≠ -d := by
    rw [eventually_all_finite (finite_Icc _ _)]
    intro d hd
    filter_upwards [vanish d (no d hd).1,vanish (-d) (no d hd).2] with n x y
    exact fun p a t b pn tn => ⟨x p a t b pn tn,y p a t b pn tn⟩
  obtain ⟨N,hn⟩ := both.exists
  obtain ⟨p,hp,t,ht,pn,tn,z⟩ := g N
  rcases z with z|z
  · exact (hn (t-p) ⟨by omega,by omega⟩ p hp t ht pn tn).1 rfl
  · exact (hn (p-t) ⟨by omega,by omega⟩ p hp t ht pn tn).2 (by omega)

theorem delay_iff (s : Far S) (t : Far T) (a : Profile S T E) (e : Reflected E) (h : ℕ) :
    Test (Overlay S T h) ↔ Delay E h := by
  rw [two_channel_iff s t]
  constructor
  · intro l
    apply Eventually.mono l
    intro r g
    obtain ⟨d,⟨u,v⟩,w⟩ := finite_choice g
    exact ⟨d,w.elim (a d).mp (fun x => (e d).mpr ((a (-d)).mp x)),by omega,v⟩
  · intro l
    apply Eventually.mono l
    intro r g N
    obtain ⟨d,hd,u,v⟩ := g
    by_cases b : (r:ℤ) < d
    · obtain ⟨p,hp,x,hx,k,j,z⟩ := (a d).mpr hd N
      exact ⟨p,hp,x,hx,k,j,Or.inl (by omega)⟩
    obtain ⟨p,hp,x,hx,k,j,z⟩ := (a (-d)).mpr ((e d).mp hd) N
    exact ⟨p,hp,x,hx,k,j,Or.inr (by omega)⟩

end Erdos332.Returns

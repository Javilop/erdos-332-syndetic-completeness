import CoreAudit

/-! No countable covering by quantitative two-hit rules, even on ternary inputs. -/
namespace Erdos332.Probe
open Set Erdos332.Patch
open scoped Classical
noncomputable section
set_option autoImplicit false

theorem no_short_run {F : Set ℕ} {L : ℕ}
    (ht : ∀ d ∈ distances F, d ∈ Ico L (2*L)) : ¬run 2 (distances F) := by
  rintro ⟨d,hd,h⟩
  have hs : ∀ a ∈ F, ∀ b ∈ F, a < b → L ≤ b-a ∧ b-a < 2*L := by
    intro a ha b hb hl
    exact ht _ ⟨by omega,a,ha,by rwa [show a+(b-a)=b by omega]⟩
  obtain ⟨_,x,hx,hx'⟩ := h 0 (by decide)
  obtain ⟨_,y,hy,hy'⟩ := h 1 (by decide)
  have hxx := hs _ hx _ hx' (by omega)
  have hyy := hs _ hy _ hy' (by omega)
  rcases lt_trichotomy x y with he | he | he
  · have hxy := hs _ hx _ hy he
    have := hs _ hx _ hy' (by omega)
    omega
  · have := hs _ hx' _ hy' (by omega)
    omega
  · have hyx := hs _ hy _ hx he
    have := hs _ hy _ hx' (by omega)
    omega

/-- The gap bound of the accepting inputs assumes every sufficiently large
integer, for one and the same rule, without deleting any of its samples. -/
theorem cofinite_range {P : Set (Set ℕ)} {R M : ℕ} (hm : 2 ≤ M)
    (tail : ∀ F ∈ farPart P R, run M (distances F)) :
    ∀ L > R, ∃ A, exactInput (L+1) A ∧ two A P := by
  intro L hL
  let T := Ico L (2*L)
  obtain ⟨A,hc,ha,hr⟩ := exact_slots (finite_room (finite_Ico L (2*L)))
  have short : ¬run (L+1) T := by
    rintro ⟨d,hd,h⟩
    have h1 := h 0 (by omega)
    have h2 := h L (by omega)
    simp only [T,mem_Ico] at h1 h2
    omega
  refine ⟨A,⟨hc,controlled short hr,?_⟩,?_⟩
  · intro j hj h
    obtain ⟨z,hz,h1,h2⟩ := h L
    obtain ⟨x,y,hx,hy,_,_,he⟩ := (mem_iff _ _).mp hz 0
    exact ha (x-y) ⟨by omega,y,hy,by rwa [show y+(x-y)=x by omega]⟩
      (show L ≤ x-y ∧ x-y < 2*L by omega)
  · intro F hF
    by_contra hn
    have ht : ∀ d ∈ distances F, d ∈ T := by
      rintro d ⟨hd,x,hx,hx'⟩
      by_contra hd'
      obtain ⟨a,b,ha',hb',_,hbx,he⟩ := (mem_iff _ _).mp (hr d hd hd') x
      exact hn ⟨b-x,x,hx,x+d,hx',by omega,by rwa [show b-x+x=b by omega],
        by rwa [show b-x+(x+d)=a by omega]⟩
    obtain ⟨d,hd,h⟩ := tail F ⟨hF,fun e he => lt_of_lt_of_le hL (ht e he).1⟩
    exact no_short_run ht ⟨d,hd,fun i hi => h i (by omega)⟩

theorem one_rule_unbounded {M : ℕ} (hm : 2 ≤ M)
    (P : ℕ → Set (Set ℕ)) (hf : ∀ i, ∀ F ∈ P i, F.Finite)
    (cover : ∀ A, exactInput M A → ∃ i, two A (P i)) :
    ∃ i R, ∀ L > R, ∃ A, exactInput (L+1) A ∧ two A (P i) := by
  obtain ⟨i,R,h⟩ := eventual P hf cover
  exact ⟨i,R,cofinite_range hm h⟩

theorem no_quantitative_menu {M : ℕ} (hm : 2 ≤ M)
    (P : ℕ → Set (Set ℕ)) (hf : ∀ i, ∀ F ∈ P i, F.Finite)
    (B : ℕ → ℕ) (guarantee : ∀ i, ∀ A ⊆ C, two A (P i) → bound (B i) A) :
    ∃ A, exactInput M A ∧ ∀ i, ¬two A (P i) := by
  by_contra hn
  have cover : ∀ A, exactInput M A → ∃ i, two A (P i) := by
    intro A he
    by_contra h
    exact hn ⟨A,he,fun i hi => h ⟨i,hi⟩⟩
  obtain ⟨i,R,h⟩ := one_rule_unbounded hm P hf cover
  obtain ⟨A,he,hp⟩ := h (R+B i+1) (by omega)
  exact he.2.2 (B i) (by omega) (guarantee i A he.1 hp)

end
#print axioms Erdos332.Probe.no_short_run
#print axioms Erdos332.Probe.cofinite_range
#print axioms Erdos332.Probe.one_rule_unbounded
#print axioms Erdos332.Probe.no_quantitative_menu
end Erdos332.Probe

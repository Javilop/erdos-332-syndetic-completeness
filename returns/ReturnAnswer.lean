import ReturnDirect
import ReturnVisits
import ReturnGeneric
import MeshAnswer

/-! The exact threshold with the original statement of the two-list
test. No new choice of answer or target is made here. -/
namespace Erdos332.Returns
open Set Interlock Filter
set_option autoImplicit false

variable {q : ℕ → ℕ} {ρ : ℕ → ℝ} {a b : ℝ} {S T : Set ℕ}

def Three (A : Set ℕ) :=
  ∀ L : ℕ, ∀ᶠ n in atTop, ∃ p t : ℕ, ∃ h : ℕ, A ∩ Icc n (n+L) ⊆ {p,p+h,t}

theorem three (s : Far S) (t : Far T) (h : ℕ) : Three (Overlay S T h) := by
  intro L
  obtain ⟨N,l⟩ := s.local (h+L)
  obtain ⟨M,u⟩ := t.local L
  filter_upwards [eventually_ge_atTop (N+M+h)] with n r
  have one : ∃ p : ℕ, ∀ z ∈ S, z ≤ n+L → n ≤ z+h → z=p := by
    by_cases v : ∃ p ∈ S, p ≤ n+L ∧ n ≤ p+h
    · obtain ⟨p,hp,x,y⟩ := v
      exact ⟨p,fun z hz f g => l (n-h) (by omega) z hz p hp
        (by omega) (by omega) (by omega) (by omega)⟩
    exact ⟨0,fun z hz f g => False.elim (v ⟨z,hz,f,g⟩)⟩
  have two : ∃ x : ℕ, ∀ z ∈ T, n ≤ z → z ≤ n+L → z=x := by
    by_cases v : ∃ x ∈ T, n ≤ x ∧ x ≤ n+L
    · obtain ⟨x,hx,f,g⟩ := v
      exact ⟨x,fun z hz y w => u n (by omega) z hz x hx y w f g⟩
    exact ⟨0,fun z hz f g => False.elim (v ⟨z,hz,f,g⟩)⟩
  obtain ⟨p,w⟩ := one
  obtain ⟨x,v⟩ := two
  refine ⟨p,x,h,?_⟩
  rintro z ⟨hz,y,f⟩
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff]
  rcases hz with ⟨r,hr,d⟩|ht
  · have := w r hr (by omega) (by omega)
    omega
  exact Or.inr (Or.inr (v z ht y f))

theorem Joint.decision (g : Joint q ρ a b) (c : Clock q) (e : Radii ρ)
    (ha : Band a) (ia : Irrational a) (ib : Irrational b) (h : ℕ) :
    (erdos_332.answer (Sample q ρ a b h) ↔ 24 ≤ h) ∧
    (∀ C : ℕ, 0 < C → (Grow (Sample q ρ a b h) C ↔ 24 ≤ h ∧ h ≤ C)) ∧
    (24 ≤ h → Width (Sample q ρ a b h) h) := by
  have ans := (g.all_delays c e (no_edge ia) (aperiodic ib) h).trans
    (delay_cutoff ha (visits ia) h)
  refine ⟨ans,?_,fun l => (g.direct c e ha l le_rfl).width (by omega)⟩
  intro C hc
  constructor
  · intro j
    refine ⟨ans.mp ⟨C,hc,j⟩,?_⟩
    rw [sample_eq] at j
    exact budget (slow_far c) (regular_far e (aperiodic ib)) hc j
  rintro ⟨l,u⟩
  exact g.direct c e ha l u

theorem Joint.spectrum (g : Joint q ρ a b) (c : Clock q) (e : Radii ρ)
    (ha : Band a) (ia : Irrational a) (ib : Irrational b) (h : ℕ) (d : ℤ) :
    d ∈ D_A (Sample q ρ a b h) ↔ d=0 ∨ d=h ∨ d= -(h:ℤ) ∨
       d ∈ Arc a ∨ d+h ∈ Arc a ∨ d-h ∈ Arc a := by
  rw [sample_eq]
  obtain ⟨v,hv,_⟩ := forty_seven ha 0
  exact Returns.spectrum (slow_far c) (regular_far e (aperiodic ib))
    (g.profile c e (no_edge ia)) (reflected a) ⟨v,hv⟩ h d

theorem family (c : Clock q) (e : Radii ρ) :
    Dense (Typical q ρ) ∧ IsGδ (Typical q ρ) ∧
    ∀ p ∈ Typical q ρ, Band p.1 →
      (∀ h : ℕ, Three (Sample q ρ p.1 p.2 h) ∧
        Width (Sample q ρ p.1 p.2 h) 47 ∧
        HasBoundedGaps (D_A (Sample q ρ p.1 p.2 h)) ∧
        (erdos_332.answer (Sample q ρ p.1 p.2 h) ↔ 24 ≤ h) ∧
        (∀ C : ℕ, 0 < C → (Grow (Sample q ρ p.1 p.2 h) C ↔ 24 ≤ h ∧ h ≤ C)) ∧
        (24 ≤ h → Width (Sample q ρ p.1 p.2 h) h)) ∧
      (∀ w : ℕ, Width (Sample q ρ p.1 p.2 0) w ↔ 47 ≤ w) := by
  obtain ⟨d,r⟩ := typical c e
  refine ⟨d,r,?_⟩
  intro p hp a
  have g := frequent c hp
  have profile := g.profile c e (no_edge hp.2.1)
  have f := regular_far (q:=q) (α:=p.1) e (aperiodic hp.2.2)
  have s := slow_far (α:=p.1) (ρ:=ρ) c
  constructor
  · intro h
    have w : Width (Sample q ρ p.1 p.2 h) 47 := by
      rw [sample_eq]; exact profile.width a h
    refine ⟨?_,w,⟨47,by decide,w⟩,g.decision c e a hp.2.1 hp.2.2 h⟩
    rw [sample_eq]; exact three s f h
  · intro w
    rw [sample_eq]; exact profile.sharp s f a (visits hp.2.1) w

end Erdos332.Returns

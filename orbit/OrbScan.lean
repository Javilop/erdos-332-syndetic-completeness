import OrbGraph
namespace Erdos332.Orbit
open scoped Classical
set_option autoImplicit false

variable {V : Type} [Fintype V] {E : V → V → Prop} {x y o : V}
variable {p n m j : ℕ}

/-- An explicit onset for periodicity. The anchor need not have minimal period. -/
theorem propagate (hc : connected E) (ho : link E o o p) (hp : 0 < p)
    (hl : link E x y n) (hj : 2*(Fintype.card V*p) ≤ j) (he : n ≡ j [MOD p]) :
    link E x y j := by
  obtain ⟨a,_,ha⟩ := hc o x
  obtain ⟨b,hb,hb'⟩ := return_phase hc hp ha
  obtain ⟨t,ht,htx,hte⟩ := short hp hb
  obtain ⟨u,hu,huy,hue⟩ := short hp (ha.join hl)
  have e : t+u ≡ j [MOD p] := by
    refine (hte.add hue).trans ?_
    rw [←add_assoc,add_comm b a]
    exact (hb'.add he).trans (by rw [zero_add])
  obtain ⟨k,hk⟩ := pad_equal e (by omega)
  rw [hk,←add_assoc,add_comm (p*k) t]
  exact (htx.join (ho.repeatN k)).join huy

theorem finite_scan (hc : connected E) (ho : link E o o p) (hp : 0 < p)
    (b : V → Bool) (m : ℕ) :
    demand E b m ↔ ∀ t < 2*(Fintype.card V*p)+p,
      ∃ d, t ≤ d ∧ d < t+m ∧ ∃ x y, b x = true ∧ b y = true ∧ link E x y d := by
  refine ⟨fun h t _ => h t,?_⟩
  intro h t
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    by_cases ht : t < 2*(Fintype.card V*p)+p
    · exact h t ht
    obtain ⟨d,h1,h2,x,y,hx,hy,hl⟩ := ih (t-p) (by omega)
    exact ⟨d+p,by omega,by omega,x,y,hx,hy,propagate hc ho hp hl (by omega)
      (by change d%p=(d+p)%p; simp)⟩

omit [Fintype V] in
theorem loop_width (ho : link E o o p) (hp : 0 < p) {b : V → Bool} (hb : b o = true) :
    demand E b p := by
  intro t
  have he := Nat.mod_add_div t p
  have ht := Nat.mod_lt t hp
  by_cases hz : t%p = 0
  · exact ⟨p*(t/p),by omega,by omega,o,o,hb,hb,ho.repeatN _⟩
  refine ⟨p*(t/p+1),?_,?_,o,o,hb,hb,ho.repeatN _⟩ <;> rw [Nat.mul_succ] <;> omega

end Erdos332.Orbit

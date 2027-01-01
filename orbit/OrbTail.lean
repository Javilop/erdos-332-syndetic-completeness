import OrbArc

namespace Erdos332.Orbit
open scoped Classical
set_option autoImplicit false

variable {V : Type} {s : ℕ → V} {E : V → V → Prop}

def recurrent (s : ℕ → V) (x : V) := ∀ n : ℕ, ∃ t ≥ n, s t = x
abbrev Core (s : ℕ → V) := {x : V // recurrent s x}
def inside (s : ℕ → V) (E : V → V → Prop) (x y : Core s) := E x.val y.val
def settled (s : ℕ → V) (k : ℕ) := ∀ t ≥ k, recurrent s (s t)

theorem eventually_core [Fintype V] (s : ℕ → V) : ∃ k, settled s k := by
  have bound (x : V) : ∃ n, ∀ t ≥ n, s t = x → recurrent s x := by
    by_cases h : recurrent s x
    · exact ⟨0,fun _ _ _ => h⟩
    unfold recurrent at h
    push Not at h
    obtain ⟨n,hn⟩ := h
    exact ⟨n,fun t ht e => (hn t ht e).elim⟩
  choose b hb using bound
  exact ⟨Finset.univ.sup b,fun t ht => hb (s t) t
    ((Finset.le_sup (f:=b) (Finset.mem_univ _)).trans ht) rfl⟩

theorem internal {k a b : ℕ} (ht : settled s k) (hs : ∀ i, E (s i) (s (i+1)))
    (ha : k ≤ a) {x y : Core s} (hx : s a = x.val) (hy : s (a+b) = y.val) :
    link (inside s E) x y b := by
  let f (i : ℕ) : Core s := ⟨s (a+i),ht (a+i) (by omega)⟩
  refine ⟨f, Subtype.ext (by simpa only [f,Nat.add_zero] using hx),
    Subtype.ext hy,fun i _ => ?_⟩
  change E (s (a+i)) (s (a+(i+1)))
  rw [←add_assoc]
  exact hs _

theorem core_connected [Fintype V] (hs : ∀ i, E (s i) (s (i+1))) :
    connected (inside s E) := by
  obtain ⟨k,hk⟩ := eventually_core s
  intro x y
  obtain ⟨a,ha,he⟩ := x.property k
  obtain ⟨b,hb,hf⟩ := y.property (a+1)
  exact ⟨b-a,by omega,internal hk hs ha he (by rwa [Nat.add_sub_of_le (by omega)])⟩

end Erdos332.Orbit

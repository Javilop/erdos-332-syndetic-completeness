import OrbPath
import OrbInk

namespace Erdos332.Orbit
open scoped Classical
set_option autoImplicit false

variable {V : Type} {E : V → V → Prop} {o : V} {K n s : ℕ}

def repeats (f : ℕ → V) (p : ℕ) := ∀ n, f (n+p) = f n

theorem repeats.many {f : ℕ → V} {p : ℕ} (h : repeats f p) (x i : ℕ) :
    f (x+p*i) = f x := by
  induction i with
  | zero => simp
  | succ i ih => rw [Nat.mul_succ,←add_assoc,h _,ih]

theorem repeats.reduce {f : ℕ → V} {p : ℕ} (h : repeats f p) (x : ℕ) :
    f x = f (x%p) := by
  simpa only [Nat.mod_add_div] using h.many (x%p) (x/p)

theorem all_orders [Fintype V] (hs : 0 < Fintype.card V) :
    ∃ c : ℕ → V, repeats c (wheel (Fintype.card V)) ∧
      ∀ a b : V, ∀ d, 0 < d → d < wheel (Fintype.card V) →
        ∃ x, c x = a ∧ c (x+d) = b := by
  let e := Fintype.equivFin V
  let c (x : ℕ) := e.symm ⟨paint (Fintype.card V) x,paint_lt hs x⟩
  refine ⟨c,fun x => ?_,fun a b d hd hl => ?_⟩
  · apply e.injective
    simp only [c,Equiv.apply_symm_apply]
    exact Fin.ext (paint_period _ _ hs)
  obtain ⟨x,h1,h2⟩ := all_colours (e a).isLt (e b).isLt hd hl
  refine ⟨x,e.injective ?_,e.injective ?_⟩
  · simpa only [c,Equiv.apply_symm_apply] using
      (show (⟨paint _ x,paint_lt hs x⟩ : Fin (Fintype.card V)) = e a from Fin.ext h1)
  simpa only [c,Equiv.apply_symm_apply] using
    (show (⟨paint _ (x+d),paint_lt hs _⟩ : Fin (Fintype.card V)) = e b from Fin.ext h2)

def reel (K : ℕ) (g : ℕ → ℕ → V) (n : ℕ) := g (n/K) (n%K)

theorem at_block (g : ℕ → ℕ → V) (t : ℕ) (hn : n < K) :
    reel K g (K*t+n) = g t n := by
  rw [reel,add_comm,Nat.add_mul_div_left _ _ (show 0<K by omega),
    Nat.add_mul_mod_self_left, Nat.div_eq_of_lt hn,Nat.mod_eq_of_lt hn,zero_add]

theorem reel_repeats (g : ℕ → ℕ → V) (hk : 0 < K) (hp : repeats g s) :
    repeats (reel K g) (K*s) := by
  intro n
  rw [reel,Nat.add_mul_div_left _ _ hk,Nat.add_mul_mod_self_left,hp,reel]

theorem reel_edges (g : ℕ → ℕ → V) (hk : 0 < K) (h : ∀ t, cycleAt E o K (g t)) :
    ∀ x, E (reel K g x) (reel K g (x+1)) := by
  intro x
  have h0 := Nat.mod_lt x hk
  have he := (h (x/K)).2.2 (x%K) h0
  have hh : reel K g (x+1) = g (x/K) (x%K+1) := by
    by_cases h1 : x%K+1 < K
    · exact (congrArg (reel K g) (show x+1=K*(x/K)+(x%K+1) by
        have := Nat.div_add_mod x K;omega)).trans (at_block g (x/K) h1)
    have hu : x%K+1=K := by omega
    have heq : x+1=K*(x/K+1)+0 := by
      rw [Nat.mul_succ];have := Nat.div_add_mod x K;omega
    rw [hu]
    exact (congrArg (reel K g) heq).trans ((at_block g _ hk).trans
      ((h _).1.trans (h (x/K)).2.1.symm))
  rw [hh]
  exact he

end Erdos332.Orbit

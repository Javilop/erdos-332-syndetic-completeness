import HallSingle

/-! A finite obstruction at a given recurrent clique rank. All input lists can coincide. -/
namespace Erdos332.Quota.Hall
open Finset Erase
open scoped Classical
set_option autoImplicit false

/-- The reciprocal Hall ratio of the graph on P exceeds p/q. -/
def light (P : Finset ℕ) (U : Set ℕ) (p q : ℕ) :=
  ∀ W ⊆ P, 0 < W.card → ∃ Y ⊆ W, Erase.independent U Y ∧ p*W.card < q*Y.card

variable {ι : Type*}

def covers (P : Finset ℕ) (U : ι → Set ℕ) :=
  ∀ x ∈ P, ∀ y ∈ P, x < y → ∃ i, y-x ∈ U i

def barrier (k : ℕ) (p q : ι → ℕ) :=
  ¬∃ (P : Finset ℕ) (U : ι → Set ℕ), P.card = k ∧ covers P U ∧ ∀ i, light P (U i) (p i) (q i)

variable {A U : Set ℕ} {a b k : ℕ} {p q : ι → ℕ}

theorem tail_light (hn : ¬atMost A U a b) (H : ℕ) :
    ∃ u, ∀ X, late A u X → (∀ x ∈ X, ∀ y ∈ X, y-x ≤ H) → light X U a b := by
  unfold atMost at hn
  push Not at hn
  obtain ⟨c,_,hc⟩ := hn
  obtain ⟨u,hu⟩ := uniform_tail hc H
  refine ⟨u,fun X hx hd W hw hp => ?_⟩
  obtain ⟨Y,hy,hi,hl⟩ := hu W (fun x h => hx x (hw h))
    (fun x h y h' => hd x (hw h) y (hw h'))
  refine ⟨Y,hy,hi,Nat.lt_of_mul_lt_mul_left (a := c) ?_⟩
  nlinarith only [hl,hp]

theorem rank_forces [Fintype ι] (hr : rankAtLeast A k) (hb : barrier k p q) :
    unobstructed (fun _ => A) p q := by
  rintro ⟨U,ht,hu⟩
  have hp : positive {d | ∃ i, d ∈ U i} := by
    rintro d ⟨i,hi⟩
    exact (hu i).1 d hi
  obtain ⟨H,hh⟩ := hr _ hp ht
  choose v hv using fun i => tail_light (hu i).2 H
  obtain ⟨X,hx,hc,he⟩ := hh (univ.sup v)
  apply hb
  refine ⟨X,U,he,fun x h1 y h2 hxy => (hc x h1 y h2 hxy).2,fun i => ?_⟩
  apply hv i X
  · exact fun x h => ⟨(hx x h).1,le_trans (le_sup (f := v) (mem_univ i)) (hx x h).2⟩
  intro x h1 y h2
  by_cases h : x < y
  · exact (hc x h1 y h2 h).1
  omega

theorem universal_rank [Fintype ι] (hk : 0 < k) (hr : rankAtLeast A k)
    (g : ℕ → ℕ) (hq : ∀ i, 0 < q i) (hb : barrier k p q)
    (X : ι → Set ℕ) (hx : ∀ i, shifted (sample g A) (p i) (q i) (X i)) : jointly X :=
  (same_lists (A := fun _ => A) (fun _ => has_sites (smaller_rank hr (show 1 ≤ k from hk)))
    (fun _ => g) hq).mp (rank_forces hr hb) X hx

theorem light_sub {P W : Finset ℕ} (h : light P U a b) (hw : W ⊆ P) :
    light W U a b := fun Y hy => h Y (Subset.trans hy hw)

theorem no_small {A V : Set ℕ}
    (tail : ∀ H : ℕ, ∃ u, ∀ X, late A u X → (∀ x ∈ X, ∀ y ∈ X, y-x ≤ H) →
      X.card ≤ k ∧ light X V a b) : ¬atMost A V a b := by
  intro h
  obtain ⟨l,H,hl,hh⟩ := h (k+1) (Nat.succ_pos _)
  obtain ⟨u,hu⟩ := tail H
  obtain ⟨X,hx,he,hd,hc⟩ := hh u
  obtain ⟨hs,hi⟩ := hu X hx hd
  obtain ⟨Y,hy,hi',hv⟩ := hi X (Subset.refl _) (by omega)
  nlinarith only [Nat.mul_le_mul_left (k+1) (show a*X.card+1 ≤ b*Y.card from hv),
    hc Y hy hi',hs]

end Erdos332.Quota.Hall

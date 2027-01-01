import OrbReel

namespace Erdos332.Orbit
open scoped Classical
set_option autoImplicit false


def colours (q K : ℕ) := (K*q)*(K*q)
abbrev Request (V : Type) (K : ℕ) := (Fin K × V) × (Fin K × V)

variable {V : Type} {E : V → V → Prop} {o : V} {K : ℕ}

def realizes (E : V → V → Prop) (o : V) (K : ℕ) (u : Request V K)
    (f : ℕ → V) := cycleAt E o K f ∧ f u.1.1 = u.1.2 ∧ f u.2.1 = u.2.2

def ticket (E : V → V → Prop) (o : V) (K : ℕ) (u : Request V K) :=
  ∃ f, realizes E o K u f

theorem dictionary (h : link E o o K) :
    ∃ B : Request V K → ℕ → V, (∀ a, cycleAt E o K (B a)) ∧
      ∀ a, ticket E o K a → realizes E o K a (B a) := by
  have hc (a : Request V K) :
      ∃ f, cycleAt E o K f ∧ (ticket E o K a → realizes E o K a f) := by
    by_cases hz : ticket E o K a
    · obtain ⟨f,hf⟩ := hz
      exact ⟨f,hf.1,fun _ => hf⟩
    obtain ⟨f,hf⟩ := h
    exact ⟨f,hf,fun e => (hz e).elim⟩
  choose B hB using hc
  exact ⟨B,fun _ => (hB _).1,fun _ => (hB _).2⟩

def hosts (E : V → V → Prop) (o : V) (K W : ℕ) (z : ℕ → V) :=
  ∀ a b : Request V K, ticket E o K a → ticket E o K b →
  ∀ r < W, (r = 0 → a = b) →
    ∃ t, z (K*t+a.1.1) = a.1.2 ∧ z (K*(t+r)+b.2.1) = b.2.2

theorem wheel_big {s : ℕ} (hs : 0 < s) : 1 < wheel s := by
  have := index_bounds hs
  exact lt_of_lt_of_le (show 1 < 16*(s*s) by omega)
    (Nat.le_mul_of_pos_right _ hs)

theorem pool [Fintype V] (hk : 0 < K) (h : link E o o K) :
    let W := wheel (colours (Fintype.card V) K)
    ∃ z, repeats z (K*W) ∧ (∀ i, E (z i) (z (i+1))) ∧ hosts E o K W z := by
  dsimp only
  have hq : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨o⟩
  have hw : Fintype.card (Request V K) = colours (Fintype.card V) K := by
    simp only [Request, Fintype.card_prod, Fintype.card_fin, colours]
  have hs : 0 < Fintype.card (Request V K) := by
    rw [hw,colours]
    exact Nat.mul_pos (Nat.mul_pos hk hq) (Nat.mul_pos hk hq)
  obtain ⟨c,hc,ht⟩ := all_orders hs
  rw [hw] at hc ht
  obtain ⟨B,hB,hb⟩ := dictionary h
  let g (t : ℕ) := B (c t)
  have he : repeats g (wheel (colours (Fintype.card V) K)) :=
    fun t => congrArg B (hc t)
  refine ⟨reel K g, reel_repeats _ hk he, reel_edges _ hk (fun t => hB _),?_⟩
  intro a b ha hd r hr hr0
  have hh : ∃ t, c t = a ∧ c (t+r) = b := by
    by_cases h0 : r = 0
    · obtain ⟨t,htt,_⟩ := ht a a 1 (by decide)
        (by rw [← hw];exact wheel_big hs)
      exact ⟨t,htt,by rw [h0,Nat.add_zero,htt,hr0 h0]⟩
    exact ht a b r (by omega) hr
  obtain ⟨t,h1,h2⟩ := hh
  refine ⟨t,?_,?_⟩
  · rw [at_block g t a.1.1.isLt]
    unfold g
    rw [h1]
    exact (hb a ha).2.1
  rw [at_block g _ b.2.1.isLt]
  unfold g
  rw [h2]
  exact (hb b hd).2.2

end Erdos332.Orbit

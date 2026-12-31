import SelectStream

/-! A single selected list preserves the whole signed recurrent set even
after translating each prefix independently. -/
namespace Erdos332.Quota.Select
open Finset
open scoped Classical
set_option autoImplicit false

variable {A B T : Set ℕ} {p i m b : ℕ} {g e : ℕ → ℕ}

theorem excludes (hp : 0 < p) (hi : i ∈ recurrent A)
    (ht : fits (sample g A) (quota p) T) : i ∉ T := by
  intro hn
  obtain ⟨N,hN⟩ := ht i (8*p) (by omega)
  let t := Nat.pair (i-1) (N+8*p)
  have ht1 : N+8*p ≤ t := Nat.right_le_pair _ _
  have hx : label t = i := by
    have := hi.1
    unfold label t
    rw [Nat.unpair_pair]
    dsimp
    omega
  have hs : t+1 ≤ start (t+1) := start_strict.id_le _
  obtain ⟨I,hI,hf,hq⟩ := hN (2*start (t+1)) (by omega)
  have hu : I.card ≤ 2*start t + (t+1)*(start t+1) := by
    rw [← hits_full hI (I : Set ℕ) (fun _ => Iff.rfl),start]
    apply many_pairs
    intro j hj hj' ha hb
    have hd := pattern g A t j hj (by rw [start]; exact hj') (by rw [hx];exact hi.2)
    rw [hx] at hd
    exact hf _ ha _ hb (by omega : 2*j < 2*j+1) hd.le (by rw [← hd] at hn; exact hn)
  have hl := margin hp (show 8*p ≤ 2*start (t+1) by omega) hq
  rw [start] at hl
  have hu' := Nat.mul_le_mul_left (4*p) hu
  have ht' := Nat.mul_le_mul_right (start t) (show 2*p ≤ t by omega)
  nlinarith only [hl,hu',ht',Nat.zero_le t,Nat.zero_le (start t)]

theorem pos_preserved (hp : 0 < p) (h : moved (sample g A) (quota p) B) :
    recurrent A ⊆ recurrent B := by
  intro i hi
  refine ⟨hi.1,?_⟩
  by_contra hn
  have ha : avoids B {i} := by
    rintro d (rfl : d = i)
    exact hn
  exact excludes hp hi (capacity_on_moves (sample_mono g A) h ha) rfl

theorem has_zero (he : StrictMono e) (hp : 0 < p) (h : moved e (quota p) B) :
    (0 : ℤ) ∈ D_A B := by
  apply (mem_iff _ _).mpr
  intro K
  obtain ⟨N,hN⟩ := h (8*p) (by omega)
  let n := N+8*p+2*K+1
  obtain ⟨t,ht⟩ := hN n (by unfold n;omega)
  let I := {i | e i + t ∈ B}
  have hl := margin hp (b := hits I n) (show 8*p ≤ n by unfold n;omega) ht
  have ex : ∃ i ≥ K, e i + t ∈ B := by
    by_contra hn
    have hs : ((range n).filter (· ∈ I)) ⊆ range K := by
      intro i hi
      apply mem_range.mpr
      exact lt_of_not_ge (fun hh => hn ⟨i,hh,(mem_filter.mp hi).2⟩)
    have hu : hits I n ≤ K := (card_le_card hs).trans (card_range _).le
    have hx : 2*K ≤ n := by unfold n;omega
    have hs' := Nat.mul_le_mul_left (2*p) (show 2*hits I n ≤ n by omega)
    nlinarith only [hl,hs',show 0 < n by unfold n;omega]
  obtain ⟨i,hi,hx⟩ := ex
  have hh : K ≤ e i+t := (hi.trans (he.id_le i)).trans (Nat.le_add_right _ _)
  exact ⟨_,_,hx,hx,hh,hh,by omega⟩

theorem preserved (hp : 0 < p) (h : moved (sample g A) (quota p) B) :
    D_A A ⊆ D_A B := by
  have hr := pos_preserved hp h
  have aux (d : ℤ) (hd : 0 < d) (ha : d ∈ D_A A) : d ∈ D_A B := by
    have heq : (d.toNat : ℤ) = d := by omega
    have h1 := (hr (show d.toNat ∈ recurrent A from ⟨by omega,by rwa [heq]⟩)).2
    rwa [heq] at h1
  intro d hd
  rcases lt_trichotomy d 0 with lt|eq|gt
  · have hh := symmetry B (aux (-d) (by omega) (symmetry A hd))
    rwa [neg_neg] at hh
  · rw [eq]
    exact has_zero (sample_mono g A) hp h
  exact aux _ gt hd

theorem preserved_fixed (h : majority (sample g A) B) : D_A A ⊆ D_A B := by
  obtain ⟨p,hp,hm⟩ := (quota_iff _ _).mp h
  exact preserved hp (fixed_is_move hm)

theorem shifted_width (h : exactWidth A m) (hp : 0 < p)
    (hs : moved (sample g A) (quota p) (near B b)) : exactWidth B (m+2*b) := by
  apply to_width
  intro z
  obtain ⟨d,hd,hl,hr⟩ := h z
  exact ⟨d,preserved hp hs hd,hl,hr⟩

end Erdos332.Quota.Select

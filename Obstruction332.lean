import Adversary332

/-! No lookahead bound that fails to tend to infinity can ensure even one
nonzero recurring difference in each of two parts of every cofinite-D input.
The obstruction can be made arbitrarily thin. -/

namespace Erdos332.Anticipation

open Set Staircase
set_option autoImplicit false

variable {h b : ℕ → ℕ} {L : ℕ} {u : ℕ → ℕ} {R : Tape → Tape}

private theorem slot_high (hs : Spacing h b L u) {x i k : ℕ}
    (hi : pairAt u L R i x) (hk : u k ≤ x) : k ≤ i := by
  by_contra! hlt
  have := separate hs hlt hi (show pairAt u L R k (u k) from Or.inl rfl)
  omega

private theorem slot_tail (hs : Spacing h b L u)
    {X : Set ℕ} (hX : X ⊆ ones (input u L R))
    {z : ℤ} (hz : z ∈ D_A X) (hne : z ≠ 0) (k : ℕ) :
    ∃ i ≥ k, u i ∈ X ∧ z.natAbs = spanAt u L R i := by
  let K := k + z.natAbs
  obtain ⟨x,y,hx,hy,h₁,h₂,he⟩ := (mem_iff _ _).mp hz (u K)
  obtain ⟨i,hi⟩ := in_input.mp (hX hx)
  obtain ⟨j,hj⟩ := in_input.mp (hX hy)
  have ix := slot_high hs hi h₁
  have jy := slot_high hs hj h₂
  unfold K at ix jy
  rcases lt_trichotomy i j with hij|hij|hij
  · have := separate hs hij hi hj; omega
  · subst j
    refine ⟨i,by omega,?_,?_⟩
    · rcases hi with hi|hi
      · exact hi ▸ hx
      rcases hj with hj|hj
      · exact hj ▸ hy
      · omega
    · unfold pairAt at hi hj; omega
  · have := separate hs hij hj hi; omega

private theorem recurring (hs : Spacing h b L u) {z : ℤ}
    (h : ∀ k, ∃ i ≥ k, spanAt u L R i = z.natAbs) :
    z ∈ D_A (ones (input u L R)) := by
  apply (mem_iff _ _).mpr
  intro N
  obtain ⟨i,hi,he⟩ := h N
  have h₁ : u i ∈ ones (input u L R) := in_input.mpr ⟨i,Or.inl rfl⟩
  have h₂ : u i+spanAt u L R i ∈ ones (input u L R) := in_input.mpr ⟨i,Or.inr rfl⟩
  have hu := hi.trans ((spacing_mono hs).id_le i)
  by_cases hp : 0 ≤ z
  · exact ⟨_,_,h₂,h₁,by omega,hu,by omega⟩
  · exact ⟨_,_,h₁,h₂,hu,by omega,by omega⟩

private theorem next_hit (hi : ∀ N, ∃ i ≥ N, red u L R i = true) (m : ℕ) :
    ∃ i, rank u L R i = m ∧ red u L R i = true := by
  have at_start (n m : ℕ) (hn : rank u L R n = m) :
      ∃ i, rank u L R i = m ∧ red u L R i = true := by
    have e := hi n
    obtain ⟨h₁,h₂⟩ := Nat.find_spec e
    have he (j : ℕ) (hj : n ≤ j) (hj' : j ≤ Nat.find e) : rank u L R j = m := by
      induction j, hj using Nat.le_induction with
      | base => exact hn
      | succ j hj ih =>
        have hz : red u L R j ≠ true :=
          fun hz => Nat.find_min e (show j < Nat.find e from hj') ⟨hj,hz⟩
        rw [rank_step,ite_eq_right hz,ih (by omega),Nat.add_zero]
    exact ⟨_,he _ h₁ le_rfl,h₂⟩
  induction m with
  | zero => exact at_start 0 0 rfl
  | succ m ih =>
    obtain ⟨i,hm,hr⟩ := ih
    exact at_start (i+1) _ (by rw [rank_step,hm,ite_eq_left hr])

private theorem red_often (hs : Spacing h b L u) (hr : Reads h R)
    (hi : ∀ N, ∃ i ≥ N, red u L R i = true) :
    Cofrequent (ones (input u L R)) ∧
      D_A (ones (input u L R) \ ones (R (input u L R))) ⊆ {0} := by
  constructor
  · refine ⟨L,fun z hz => recurring hs (fun k => ?_)⟩
    let m := Nat.pair (z.natAbs-L-1) k
    obtain ⟨i,hm,hred⟩ := next_hit hi m
    have hk : k ≤ m := Nat.right_le_pair _ _
    have := rank_le u L R i
    refine ⟨i,by omega,?_⟩
    rw [spanAt,span,ite_eq_left hred,hm]
    unfold m
    rw [Nat.unpair_pair]
    dsimp; omega
  · intro z hz
    change z = 0
    by_contra hn
    obtain ⟨k,hk,_⟩ := next_hit hi z.natAbs
    obtain ⟨i,hi',he,hw⟩ := slot_tail (R := R) (X := ones (input u L R) \ ones (R (input u L R))) hs (fun _ hx => hx.1) hz hn k
    have hred : red u L R i ≠ true := by
      rw [← prediction hs hr]
      exact he.2
    rw [spanAt,span,ite_eq_right hred] at hw
    have := rank_mono u L R hi'
    omega

private theorem red_finite (hs : Spacing h b L u) (hr : Reads h R)
    (hi : ¬∀ N, ∃ i ≥ N, red u L R i = true) :
    Cofrequent (ones (input u L R)) ∧
      D_A (ones (input u L R) ∩ ones (R (input u L R))) ⊆ {0} := by
  obtain ⟨N,hN⟩ := not_forall.mp hi
  have quiet (i : ℕ) (hi : N ≤ i) : red u L R i ≠ true := fun he => hN ⟨i,hi,he⟩
  have frozen (i : ℕ) (hi : N ≤ i) : rank u L R i = rank u L R N := by
    induction i, hi using Nat.le_induction with
    | base => rfl
    | succ i hi ih => rw [rank_step,ite_eq_right (quiet i hi),ih,Nat.add_zero]
  constructor
  · refine ⟨L+rank u L R N,fun z hz => recurring hs (fun k => ?_)⟩
    let i := Nat.pair (z.natAbs-L-rank u L R N-1) (N+k)
    have hli : N+k ≤ i := Nat.right_le_pair _ _
    refine ⟨i,by omega,?_⟩
    rw [spanAt,span,ite_eq_right (quiet i (by omega)),frozen i (by omega)]
    unfold i
    rw [Nat.unpair_pair]
    dsimp; omega
  · intro z hz
    change z = 0
    by_contra hn
    obtain ⟨i,hi,he,_⟩ := slot_tail (R := R) (X := ones (input u L R) ∩ ones (R (input u L R))) hs (fun _ hx => hx.1) hz hn N
    exact quiet i hi ((prediction hs hr i).symm.trans he.2)

/-- The single red output need not be a subset of the input. We cut it down
and even give blue the entire rest of the input. -/
theorem obstruction (hn : ¬Grows h) (hb : Grows b) (R : Tape → Tape) (hr : Reads h R) :
    ∃ a : Tape, Cofrequent (ones a) ∧ BanachZero (ones a) ∧ a ∈ budget b ∧
      (D_A (ones a ∩ ones (R a)) ⊆ {0} ∨ D_A (ones a \ ones (R a)) ⊆ {0}) := by
  obtain ⟨L,u,hs⟩ := spacing_of_failure hn hb
  obtain ⟨hd,hc⟩ := sparse_input hs R
  refine ⟨input u L R,?_⟩
  by_cases hi : ∀ N, ∃ i ≥ N, red u L R i = true
  · obtain ⟨hf,he⟩ := red_often hs hr hi
    exact ⟨hf,hd,hc,Or.inr he⟩
  · obtain ⟨hf,he⟩ := red_finite hs hr hi
    exact ⟨hf,hd,hc,Or.inl he⟩

end Erdos332.Anticipation

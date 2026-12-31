import LawBridge

/-! No finite state space works, even with a clock, arbitrary choices
and monotone finite observations of unrestricted complexity. -/
namespace Erdos332.Quota.Law
set_option autoImplicit false

variable {Q : Type} [Finite Q] {M : Machine Q} {p : ℕ} {A : Set ℕ}
    {t : ℕ → ℕ} {L : Q → Q → Prop}

theorem recurrent_edge (ht : StrictMono t) (hL : regular M t L)
    (h : accepts M p A) : often fun i => cycleRule M t L p i A := by
  obtain ⟨f,a,ha,hf⟩ := h
  have key (i : ℕ) (hi : a ≤ t i) (hv : ∃ n, t i ≤ n ∧ n < t (i+1) ∧ visit M p A f n) :
      mark M p A (t i) (t (i+1)) (f (t i)) (f (t (i+1))) :=
    ⟨f,fun n hn _ => ha n (hi.trans hn),rfl,rfl,hv⟩
  have hb : often fun i => ∃ c : Q × Q, a ≤ t i ∧ f (t i) = c.1 ∧ f (t (i+1)) = c.2 ∧
      ∃ n, t i ≤ n ∧ n < t (i+1) ∧ visit M p A f n := by
    intro K
    obtain ⟨n,hn,hv⟩ := hf (t (a+K))
    have h0 := le_trans (ht.monotone (Nat.zero_le _)) hn
    obtain ⟨hl,hr⟩ := piece_range ht h0
    have hu := ht.lt_iff_lt.mp (lt_of_le_of_lt hn hr)
    have h1 : piece t n ≤ t (piece t n) := ht.id_le _
    exact ⟨piece t n,by omega,(f (t (piece t n)),f (t (piece t n+1))),
      by omega,rfl,rfl,n,hl,hr,hv⟩
  obtain ⟨c,hc⟩ := finite_choice hb
  intro K
  obtain ⟨i,hi,h1,h2,h3,h4⟩ := hc K
  obtain ⟨j,hj,_,hj1,_⟩ := hc (i+2)
  refine ⟨i,hi,c,?_,?_⟩
  · rw [← hL (i+1) j hj]
    exact ⟨f,fun n hn _ => ha n (h1.trans ((ht (Nat.lt_succ_self _)).le.trans hn)),h3,hj1⟩
  rw [← h2,← h3]
  exact key i h1 h4

theorem collapse (M : Machine Q) :
    ∃ R : Rule, upward R ∧ localRule R ∧
    ∀ p A, accepts M p A ↔ often fun i => R p i A := by
  obtain ⟨t,L,ht,hL⟩ := pair_color (link M)
  exact ⟨cycleRule M t L, cycle_up, cycle_local, fun _ _ =>
    ⟨recurrent_edge ht hL,pump ht hL⟩⟩

theorem memory_limit (M : Machine Q)
    (hs : ∀ p A, accepts M p A → HasBoundedGaps (D_A A)) (g : ℕ → ℕ) :
    ∃ A : Set ℕ, D_A A = Set.univ ∧ erdos_332.answer A ∧ (∀ p, ¬accepts M p A) ∧
      ∃ (X : ℕ → Seed) (x : ℕ → ℕ), A = ladder X ∧ stepper X x ∧
        ∀ j, j+g j ≤ x j := by
  obtain ⟨R,hu,hl,he⟩ := collapse M
  have hr : reliable R := fun p A h => hs p A ((he p A).mpr h)
  obtain ⟨A,hA,hN,hx⟩ := no_fixed hu hl hr g
  refine ⟨A,hA,(direct _).mpr ?_,?_,hx⟩
  · rw [hA]
    exact ⟨1,by decide,fun z => ⟨z,Set.mem_univ _,le_rfl,by omega⟩⟩
  intro p h
  obtain ⟨N,hn⟩ := hN p
  obtain ⟨n,h1,h2⟩ := (he p A).mp h N
  exact hn n h1 h2

end Erdos332.Quota.Law

import QuotaSeparation

/-! Reduction from the existence of an infinite clique. No symmetry is needed. -/
namespace Erdos332.Quota
set_option autoImplicit false

def clique (G : Graph) : Prop :=
  ∃ C : Set ℕ, C.Infinite ∧ ∀ x ∈ C, ∀ y ∈ C, x ≠ y → G x y

def code (G : Graph) (x y : ℕ) : Prop :=
  0 < x ∧ 0 < y ∧
  (x = 1 ∨ y = 1 ∨ (tick x ≠ tick y ∧ ¬G (tick x) (tick y)))

theorem unbounded_index {T : Set ℕ} (ht : thick T) :
    (tick '' T).Infinite := by
  intro hf
  obtain ⟨K,hK⟩ := hf.bddAbove
  obtain ⟨z,hz,h⟩ := ht (start (K+1)+1) (by omega)
  let d := z + start (K+1)
  have hd : d ∈ T := h d (by unfold d; omega) (by unfold d; omega)
  have hu : tick d ≤ K := hK ⟨d,hd,rfl⟩
  have hl : start (K+1) ≤ d := Nat.le_add_left _ _
  have hx : K+1 ≤ tick d := Nat.le_findGreatest (P := fun i => start i ≤ d)
    (le_trans (show K+1 ≤ start (K+1) from start_strict.id_le _) hl) hl
  omega

theorem code_iff (G : Graph) : controls (code G) ↔ ¬clique G := by
  constructor
  · rintro h ⟨C,hC,hg⟩
    let T := {d : ℕ | 1 < d ∧ tick d ∈ C}
    have hp : positive T := fun _ h => lt_trans (by decide : 0 < 1) h.1
    have ht : thick T := by
      intro m _
      obtain ⟨t,hc,hu⟩ := hC.exists_notMem_finite (Set.finite_Iic (m+1))
      have ht : m+1 < t := lt_of_not_ge hu
      have hs : t ≤ start t := start_strict.id_le _
      refine ⟨start t,by omega,fun d hd he => ⟨by omega,?_⟩⟩
      have hw : m ≤ (t+1)*(start t+1) := by nlinarith
      rw [tick_block hd (by rw [start]; omega)]
      exact hc
    apply h T hp ht
    intro x y he hx hy
    have hx1 := hx.1
    have hy1 := hy.1
    rcases he.2.2 with hh|hh|⟨hne,hn⟩
    · omega
    · omega
    exact hn (hg _ hx.2 _ hy.2 hne)
  intro h T hp ht hi
  apply h
  refine ⟨tick '' T,unbounded_index ht,?_⟩
  rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ hne
  by_contra hn
  exact hi x y ⟨hp x hx,hp y hy,Or.inr (Or.inr ⟨hne,hn⟩)⟩ hx hy

theorem reduction (G : Graph) (g : ℕ → ℕ) :
    ∃ e, emitter e (code G) ∧ (∀ i, g i ≤ e i) ∧
      ((∀ A, majority e A → HasBoundedGaps (D_A A)) ↔ ¬clique G) ∧
      ((∀ A, meets e (quota 2) A → HasBoundedGaps (D_A A)) ↔ ¬clique G) := by
  have h : ∃ x y, code G x y := ⟨1,1,by decide,by decide,Or.inl rfl⟩
  obtain ⟨e,he,hg⟩ := make_emitter h (fun _ _ h => ⟨h.1,h.2.1⟩) g
  refine ⟨e,he,hg,(graph_criterion he).symm.trans (code_iff G),?_⟩
  rw [← code_iff]
  constructor
  · intro h T hp ht hi
    have hm : meets e (quota 2) (traceSet e T) := by
      intro k _
      refine ⟨4*k,?_⟩
      intro n hn
      have hx := hits_mono (e ⁻¹' traceSet e T) (show 4*(n/4) ≤ n by omega)
      rw [(readings he.inc T).1] at hx
      have hu : quota 2 n ≤ hits (e ⁻¹' traceSet e T) n + 4 := by
        unfold quota
        omega
      have hh := Nat.mul_le_mul_left k hu
      rw [Nat.mul_add] at hh
      omega
    exact (obstruction _).mpr ⟨T,hp,ht,trace_avoids he hi hp⟩ (h _ hm)
  intro hc A hm
  exact graph_forces he hc ((quota_iff e A).mpr ⟨2,by decide,hm⟩)

end Erdos332.Quota

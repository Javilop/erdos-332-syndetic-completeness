import LawEarn

/-! Existence of successful codes, including the half baseline for
infinite inputs which need not have any positive recurring difference. -/
namespace Erdos332.Quota.Law
set_option autoImplicit false

def target (A : Set ℕ) (p : ℕ) : Prop :=
  A.Infinite ∧ (0 < p → exactWidth A p)

variable {a : Tape} {A : Set ℕ} {p z : ℕ}

theorem exact_target (h : exactWidth A p) : target A p := by
  refine ⟨?_,fun _ => h⟩
  obtain ⟨d,hd,_⟩ := h 0
  intro hf
  obtain ⟨u,hu⟩ := hf.bddAbove
  obtain ⟨x,_,hx,_,hl,_⟩ := (mem_iff _ _).mp hd (u+1)
  exact (not_lt_of_ge (hu hx)) hl

theorem block_pass (ha : reads a A) (h : target A p) (hz : 0 < z)
    (k u : ℕ) : ∃ c, atLevel a p (block z k u c) := by
  obtain ⟨c,hc⟩ := block_earn ha h.1 hz k u
  refine ⟨c,?_⟩
  unfold atLevel price
  rw [(block_shape ..).2]
  by_cases hp : 0 < p
  · rw [max_eq_right hp]
    have hg := earn_all (h.2 hp) hp hz k
    have hh := Nat.mul_le_mul_left p hc
    nlinarith only [hg,hh]
  rw [show p = 0 by omega]
  norm_num
  omega

theorem cell_pass (ha : reads a A) (h : target A p) (hz : 0 < z)
    (k t u : ℕ) : ∃ c, atLevel a p (cell z k t u c) := by
  induction t generalizing u with
  | zero => exact ⟨0,by simp [cell,atLevel,count]⟩
  | succ t ih =>
    obtain ⟨c,hc⟩ := block_pass ha h hz k u
    obtain ⟨d,hd⟩ := ih (after u (block z k u c))
    refine ⟨Nat.pair c d,?_⟩
    rw [cell,(digits ..).1,(digits ..).2]
    exact at_add hc hd

theorem pack_pass (ha : reads a A) (h : target A p)
    (t : ℕ) (l : List ℕ) (u : ℕ) : ∃ c, wins a p (pack t l u c) := by
  induction l generalizing u with
  | nil => exact ⟨0,by simp [wins,pack]⟩
  | cons j l ih =>
    obtain ⟨c,hc⟩ := cell_pass ha h (show 0 < source j by unfold source;omega) (span j) t u
    obtain ⟨d,hd⟩ := ih (after u (cell (source j) (span j) t u c))
    refine ⟨Nat.pair c d,?_⟩
    rw [pack,(digits ..).1,(digits ..).2]
    intro s hs
    rcases List.mem_cons.mp hs with eq|hh
    · rwa [eq]
    exact hd _ hh

theorem available (ha : reads a A) (h : target A p) (t : ℕ) :
    ∃ c, wins a p (bank t c) :=
  pack_pass ha h t (List.range t) t

end Erdos332.Quota.Law

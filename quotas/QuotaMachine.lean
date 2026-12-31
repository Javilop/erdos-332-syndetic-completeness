import QuotaEdges

/-! Any nonempty graph on positive labels admits this construction. -/
namespace Erdos332.Quota
open scoped Classical
set_option autoImplicit false

theorem make_pairs (d g : ℕ → ℕ) (h : ∀ i, 0 < d i) :
    ∃ e, StrictMono e ∧ spaced e ∧ (∀ i, inside e i = d i) ∧ ∀ i, g i ≤ e i := by
  let budget (j : ℕ) := g (2*j) + g (2*j+1)
  let a : ℕ → ℕ := Nat.rec (budget 0)
    (fun j u => u + d j + j + 1 + budget (j+1))
  have ha (j : ℕ) : budget j ≤ a j := by
    cases j with
    | zero => exact le_rfl
    | succ i =>
      change budget (i+1) ≤ a i + d i + i + 1 + budget (i+1)
      omega
  have hh (j : ℕ) : a j + d j + j < a (j+1) := by
    change a j + d j + j < a j + d j + j + 1 + budget (j+1)
    omega
  obtain ⟨e,he,hp⟩ := threading (fun i => (a i,a i + d i))
    (fun i => Nat.lt_add_of_pos_right (h i))
    (fun i => lt_of_le_of_lt (Nat.le_add_right _ _) (hh i))
  refine ⟨e,he,?_,?_,?_⟩
  · intro j
    rw [(hp j).2,(hp (j+1)).1]
    exact hh j
  · intro j
    unfold inside
    rw [(hp j).1,(hp j).2]
    exact Nat.add_sub_cancel_left _ _
  intro i
  let j := i/2
  have hn := ha j
  unfold budget at hn
  rcases (show i = 2*j ∨ i = 2*j+1 by unfold j; omega) with hi|hi
  · rw [hi,(hp j).1]
    exact le_trans (Nat.le_add_right _ _) hn
  rw [hi,(hp j).2]
  exact le_trans (le_trans (Nat.le_add_left _ _) hn) (Nat.le_add_right _ _)

theorem graph_sequence {G : Graph} (h : ∃ x y, G x y) :
    ∃ f : ℕ → ℕ × ℕ, (∀ t, G (f t).1 (f t).2) ∧
       ∀ x y, G x y → ∀ K, ∃ t ≥ K, f t = (x,y) := by
  obtain ⟨a,b,hab⟩ := h
  let decode (t : ℕ) := Nat.unpair (Nat.unpair t).1
  let f (t : ℕ) := if G (decode t).1 (decode t).2 then decode t else (a,b)
  refine ⟨f,?_,?_⟩
  · intro t
    unfold f
    split
    · assumption
    exact hab
  intro x y he K
  refine ⟨Nat.pair (Nat.pair x y) K,Nat.right_le_pair _ _,?_⟩
  simp [f,decode,Nat.unpair_pair,he]

theorem make_emitter {G : Graph} (h : ∃ x y, G x y)
    (hp : ∀ x y, G x y → 0 < x ∧ 0 < y) (g : ℕ → ℕ) :
    ∃ e, emitter e G ∧ ∀ i, g i ≤ e i := by
  obtain ⟨f,hf,hr⟩ := graph_sequence h
  let d (i : ℕ) := if i%2 = 0 then (f (tick (i/2))).1 else (f (tick (i/2))).2
  have hd (i : ℕ) : 0 < d i := by
    unfold d
    split
    · exact (hp _ _ (hf _)).1
    exact (hp _ _ (hf _)).2
  obtain ⟨e,he,hs,hl,hg⟩ := make_pairs d g hd
  have first (i : ℕ) : leftLabel e i = (f (tick i)).1 := by
    unfold leftLabel
    rw [hl]
    unfold d
    rw [ite_eq_left (show 2*i%2 = 0 by omega),show 2*i/2 = i by omega]
  have second (i : ℕ) : rightLabel e i = (f (tick i)).2 := by
    unfold rightLabel
    rw [hl]
    unfold d
    rw [ite_eq_right (show (2*i+1)%2 ≠ 0 by omega),show (2*i+1)/2 = i by omega]
  refine ⟨e,⟨he,hs,?_,?_⟩,hg⟩
  · intro j
    rw [first,second]
    exact hf _
  intro x y hxy K
  obtain ⟨t,ht,ht'⟩ := hr x y hxy K
  refine ⟨t,ht,fun j lo hi => ?_⟩
  rw [first,second,tick_block lo hi,ht']
  trivial

end Erdos332.Quota

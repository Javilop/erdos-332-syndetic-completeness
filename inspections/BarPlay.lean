import BarPending

namespace Erdos332.Quota.Law.Fixed.Inspection
set_option autoImplicit false

/-! A schedule stops exactly when its pending tree is well founded.
The same challenge can be tested using finite subsets or prefixes. -/
def play (f : ℕ → ℕ) : ℕ → Node :=
  Nat.rec [] (fun i s => f i :: s)

theorem play_step (f : ℕ → ℕ) (n : ℕ) : play f (n+1) = f n :: play f n := rfl
theorem play_length (f : ℕ → ℕ) (n : ℕ) : (play f n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [play_step,List.length_cons,ih]

theorem entry_play (f : ℕ → ℕ) (n : ℕ) (q : Request) :
    q ∈ entries (play f n) ↔ q.1 < n ∧ q.2 = f q.1 := by
  induction n with
  | zero => simp [play,entries]
  | succ n ih =>
    rw [play_step,entries,play_length,List.mem_cons,ih]
    rcases q with ⟨i,t⟩
    simp only [Prod.mk.injEq]
    by_cases h : i = n
    · simp [h]
    rw [show (i < n + 1) = (i < n) from propext (by omega)]
    simp [h]

theorem stop_iff (T : Plan) :
    stops T ↔ ∀ f, ∃ n, ¬pending T (play f n) := by
  constructor
  · intro h f
    obtain ⟨l,b,hf,hb⟩ := h f
    obtain ⟨k,hk⟩ := ((l.finite_toSet).image Prod.fst).bddAbove
    refine ⟨k+1,fun hp => hp l (fun q hq => (entry_play ..).mpr ⟨?_,hf q hq⟩) b hb⟩
    exact Nat.lt_succ_of_le (hk ⟨q,hq,rfl⟩)
  intro h f
  obtain ⟨n,hn⟩ := h f
  unfold pending at hn
  push Not at hn
  obtain ⟨l,hl,b,hb⟩ := hn
  exact ⟨l,b,fun q hq => ((entry_play ..).mp (hl hq)).2,hb⟩

theorem node_step {S : Node → Prop} {s : Node} (hn : ¬Acc (child S) s) :
    ∃ x, S (x :: s) ∧ ¬Acc (child S) (x :: s) := by
  by_contra! h
  apply hn
  exact Acc.intro s <| by
    rintro u ⟨x,rfl,hx⟩
    exact h x hx

theorem path_of_inaccessible {S : Node → Prop} (hn : ¬Acc (child S) []) :
    ∃ f, ∀ n, S (play f (n+1)) := by
  classical
  let next (s : Node) := if h : ¬Acc (child S) s then (node_step h).choose else 0
  let v : ℕ → Node := Nat.rec [] (fun _ s => next s :: s)
  let f (n : ℕ) := next (v n)
  have he (n : ℕ) : play f n = v n := by
    induction n with
    | zero => rfl
    | succ n ih => rw [play_step,ih]
  have hx (n : ℕ) : S (v (n+1)) ∧ ¬Acc (child S) (v (n+1)) := by
    have hu (w : Node) (h : ¬Acc (child S) w) :
        S (next w :: w) ∧ ¬Acc (child S) (next w :: w) := by
      simp only [next,dite_eq_left h]
      exact (node_step h).choose_spec
    induction n with
    | zero => exact hu [] hn
    | succ n ih => exact hu _ ih.2
  exact ⟨f,fun n => (he _).symm ▸ (hx n).1⟩

theorem no_chain {S : Node → Prop} {g : ℕ → Node}
    (hc : ∀ i, child S (g (i+1)) (g i)) (n : ℕ) : ¬Acc (child S) (g n) := by
  suffices hh : ∀ s, Acc (child S) s → ∀ i, g i ≠ s from fun h => hh _ h n rfl
  intro s h
  induction h with
  | intro s _ ih =>
    rintro i rfl
    exact ih _ (hc i) (i+1) rfl

theorem terminates (T : Plan) : stops T ↔ Acc (child (pending T)) [] := by
  rw [stop_iff]
  constructor
  · intro h
    by_contra hn
    obtain ⟨f,hf⟩ := path_of_inaccessible hn
    obtain ⟨n,hh⟩ := h f
    exact hh (pending_parent (hf n))
  intro h f
  by_contra! hf
  exact no_chain (g := play f) (S := pending T)
    (fun n => ⟨_,play_step f n,hf _⟩) 0 h

end Erdos332.Quota.Law.Fixed.Inspection

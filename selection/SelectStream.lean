import SelectSlot

/-! The finite algorithm and its pointwise limit. Pair slots are divided
into predetermined phases. The algorithm tries one pair at a time. -/
namespace Erdos332.Quota.Select
set_option autoImplicit false

def target (j : ℕ) := label (Nat.findGreatest (fun t => start t ≤ j) j)

theorem target_eq (j : ℕ) : target j = label (tick j) := by rfl

def lower (g : ℕ → ℕ) (j : ℕ) := max (g (2*j)) (g (2*j+1))

def chain (f : ℕ → ℕ → ℕ × ℕ) (g : ℕ → ℕ) : ℕ → ℕ × ℕ
  | 0 => f (target 0) (lower g 0)
  | j+1 => f (target (j+1)) (max (lower g (j+1)) ((chain f g j).2 + (j+1)))

def weave (w : ℕ → ℕ × ℕ) (i : ℕ) : ℕ :=
  if i%2 = 0 then (w (i/2)).1 else (w (i/2)).2

def pass (g : ℕ → ℕ) (a : ℕ → Bool) (n : ℕ) : ℕ → ℕ :=
  weave (chain (probe a n) g)

noncomputable def pairs (g : ℕ → ℕ) (A : Set ℕ) := chain (slot A) g

noncomputable def sample (g : ℕ → ℕ) (A : Set ℕ) : ℕ → ℕ :=
  weave (pairs g A)

variable {a c : ℕ → Bool} {A : Set ℕ} {n : ℕ} (g : ℕ → ℕ)

theorem pass_local (h : ∀ i < n, a i = c i) : pass g a n = pass g c n := by
  have hp : probe a n = probe c n := funext fun d => funext (probe_local h d)
  rw [pass,pass,hp]

theorem pairs_limit (ha : reads a A) (j : ℕ) :
    ∃ k, ∀ n ≥ k, chain (probe a n) g j = pairs g A j := by
  unfold pairs
  induction j with
  | zero => exact probe_limit ha (target 0) (lower g 0)
  | succ j ih =>
    obtain ⟨k,hk⟩ := ih
    obtain ⟨l,hl⟩ := probe_limit ha (target (j+1))
      (max (lower g (j+1)) ((chain (slot A) g j).2 + (j+1)))
    refine ⟨k+l,fun n hn => ?_⟩
    simp only [chain, hk n (by omega), hl n (by omega)]

theorem settles (ha : reads a A) (i : ℕ) :
    ∃ k, ∀ n ≥ k, pass g a n i = sample g A i := by
  obtain ⟨k,hk⟩ := pairs_limit g ha (i/2)
  exact ⟨k,fun n h => by simp only [pass,sample,weave,hk n h]⟩

theorem weave_eq (w : ℕ → ℕ × ℕ) (j : ℕ) :
    weave w (2*j) = (w j).1 ∧ weave w (2*j+1) = (w j).2 := by
  unfold weave
  rw [ite_eq_left (show (2*j)%2 = 0 by omega),ite_eq_right (show (2*j+1)%2 ≠ 0 by omega),
    show 2*j/2 = j by omega,show (2*j+1)/2 = j by omega]
  trivial

theorem positions (A : Set ℕ) (j : ℕ) :
    sample g A (2*j) = (pairs g A j).1 ∧ sample g A (2*j+1) = (pairs g A j).2 :=
  weave_eq _ _

theorem stage (A : Set ℕ) (j : ℕ) :
    ∃ u ≥ lower g j, pairs g A j = slot A (target j) u := by
  cases j with
  | zero => exact ⟨_,le_rfl,rfl⟩
  | succ j => exact ⟨_,le_max_left _ _,rfl⟩

theorem sample_order (A : Set ℕ) (j : ℕ) :
    lower g j ≤ sample g A (2*j) ∧ sample g A (2*j) < sample g A (2*j+1) := by
  obtain ⟨u,hu,hw⟩ := stage g A j
  rw [(positions g A j).1,(positions g A j).2,hw]
  have h := slot_order A (show 0 < target j from Nat.succ_pos _) u
  exact ⟨hu.trans h.1,h.2⟩

theorem separation (A : Set ℕ) (j : ℕ) :
    sample g A (2*j+1) + (j+1) ≤ sample g A (2*(j+1)) := by
  rw [(positions g A j).2,(positions g A (j+1)).1]
  unfold pairs
  simp only [chain]
  exact le_trans (le_max_right _ _) (slot_order A
    (show 0 < target (j+1) from Nat.succ_pos _) _).1

theorem sample_mono (A : Set ℕ) : StrictMono (sample g A) := by
  apply strictMono_nat_of_lt_succ
  intro i
  let j := i/2
  rcases (show i = 2*j ∨ i = 2*j+1 by unfold j; omega) with hi|hi
  · rw [hi]
    exact (sample_order g A j).2
  rw [hi,show 2*j+1+1 = 2*(j+1) by omega]
  exact lt_of_lt_of_le (Nat.lt_add_of_pos_right (Nat.succ_pos _)) (separation g A j)

theorem above (A : Set ℕ) (i : ℕ) : g i ≤ sample g A i := by
  let j := i/2
  obtain ⟨h,h'⟩ := sample_order g A j
  unfold lower at h
  rcases (show i = 2*j ∨ i = 2*j+1 by unfold j; omega) with hi|hi
  · rw [hi]
    exact le_trans (le_max_left _ _) h
  rw [hi]
  exact le_trans (le_max_right _ _) (h.trans h'.le)

theorem sample_mem (ha : A.Infinite) : Set.range (sample g A) ⊆ A := by
  rintro _ ⟨i,rfl⟩
  obtain ⟨u,_,hw⟩ := stage g A (i/2)
  unfold sample weave
  rw [hw]
  split
  · exact (slot_mem ha _ _).1
  exact (slot_mem ha _ _).2

theorem pattern (A : Set ℕ) (t j : ℕ) (h : start t ≤ j) (h' : j < start (t+1))
    (hd : (label t : ℤ) ∈ D_A A) : inside (sample g A) j = label t := by
  obtain ⟨u,_,hw⟩ := stage g A j
  unfold inside
  rw [(positions g A j).2,(positions g A j).1,hw,target_eq,tick_block h h']
  exact slot_gap hd u

end Erdos332.Quota.Select

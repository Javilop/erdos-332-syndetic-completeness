import FixEscape

/-! A moving-marker construction. All stages may update all the markers
in parallel. A marker which moves goes strictly beyond the current stage.
Only the prefix through marker n can affect the decision at position n. -/
namespace Erdos332.Quota.Law.Fixed
set_option autoImplicit false

abbrev Alarm := ℕ × ℕ × List ℕ × ℕ → Bool
def gap (j : ℕ) := left j + 1
def footprint (x : ℕ → ℕ) (j : ℕ) :=
  (List.range j).flatMap (fun i => [x i,x i + gap i])
def extend (l : List ℕ) (j x : ℕ) := l ++ [x,x + gap j]
def calm (a : Alarm) :=
  ∀ (i : ℕ) (l : List ℕ), ∃ M, ∀ x ≥ M, ∀ s, a (s,i,l,x) = false
def move (a : Alarm) (x : ℕ → ℕ) (s i : ℕ) :=
  bif a (s,i,footprint x i,x i) then x i + s + 1 else x i
def path (a : Alarm) : ℕ → (ℕ → ℕ)
  | 0 => id
  | s+1 => fun i => move a (path a s) s i

theorem footprint_succ (x : ℕ → ℕ) (j : ℕ) :
    footprint x (j+1) = extend (footprint x j) j (x j) := by
  simp [footprint,List.range_succ,extend]

theorem footprint_eq {x y : ℕ → ℕ} {j : ℕ} (h : ∀ i < j, x i = y i) :
    footprint x j = footprint y j := by
  exact List.flatMap_congr fun i hi => by rw [h i (List.mem_range.mp hi)]

variable {a : Alarm}

theorem moves_right (a : Alarm) (s i : ℕ) :
    path a (s+1) i = path a s i ∨ path a s i + s < path a (s+1) i := by
  simp only [path,move]
  cases a (s,i,footprint (path a s) i,path a s i) <;> simp

theorem path_mono (a : Alarm) (i : ℕ) : Monotone (fun s => path a s i) := by
  apply monotone_nat_of_le_succ
  intro s
  change path a s i ≤ path a (s+1) i
  have := moves_right a s i
  omega

theorem from_index (a : Alarm) (s i : ℕ) : i ≤ path a s i :=
  (show i = path a 0 i from rfl).le.trans (path_mono a i (Nat.zero_le s))

theorem settles {u : ℕ → ℕ} (hu : Monotone u) (S M : ℕ)
    (h : ∀ s ≥ S, M ≤ u s → u (s+1) = u s) :
    ∃ B, ∀ n ≥ B, u n = u B := by
  by_cases hg : ∃ t, M ≤ u t
  · obtain ⟨t,ht⟩ := hg
    refine ⟨S+t,?_⟩
    intro n hn
    induction n,hn using Nat.le_induction with
    | base => rfl
    | succ i hi ih => rw [h _ (by omega) (ht.trans (hu (by omega : t ≤ i))),ih]
  push Not at hg
  have hb : BddAbove (Set.range u) := ⟨M,by rintro _ ⟨i,rfl⟩;exact (hg i).le⟩
  obtain ⟨j,hj⟩ := Nat.sSup_mem (Set.range_nonempty u) hb
  refine ⟨j,fun n hn => le_antisymm ?_ (hu hn)⟩
  rw [hj]
  exact le_csSup hb ⟨n,rfl⟩

theorem prefix_settles (ha : calm a) (k : ℕ) :
    ∃ S, ∀ n ≥ S, ∀ i < k, path a n i = path a S i := by
  induction k with
  | zero => exact ⟨0,fun _ _ _ h => (Nat.not_lt_zero _ h).elim⟩
  | succ k ih =>
    obtain ⟨S,hS⟩ := ih
    obtain ⟨M,hM⟩ := ha k (footprint (path a S) k)
    have ht (s : ℕ) (hs : S ≤ s) (hu : M ≤ path a s k) :
        path a (s+1) k = path a s k := by
      simp only [path,move,footprint_eq (hS s hs),hM _ hu s]
      rfl
    obtain ⟨B,hB⟩ := settles (path_mono a k) S M ht
    refine ⟨B+S,?_⟩
    intro n hn i hi
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hh|rfl
    · exact (hS n (by omega) i hh).trans (hS (B+S) (by omega) i hh).symm
    exact (hB n (by omega)).trans (hB (B+S) (by omega)).symm

def finalState (a : Alarm) (x : ℕ → ℕ) : Prop :=
  ∀ i, ∃ S, ∀ n ≥ S, path a n i = x i

theorem converges (ha : calm a) : ∃ x, finalState a x := by
  choose t ht using prefix_settles ha
  exact ⟨fun i => path a (t (i+1)) i,fun i =>
    ⟨t (i+1),fun n hn => ht _ n hn _ (Nat.lt_succ_self i)⟩⟩

theorem final_prefix {x : ℕ → ℕ} (h : finalState a x) (k : ℕ) :
    ∃ S, ∀ n ≥ S, ∀ i < k, path a n i = x i :=
  compact_nat _ h k

theorem silence {x : ℕ → ℕ} (h : finalState a x) (j : ℕ) :
    ∃ S, ∀ s ≥ S, a (s,j,footprint x j,x j) = false := by
  obtain ⟨S,hS⟩ := final_prefix h (j+1)
  refine ⟨S,fun s hs => Bool.eq_false_iff.mpr fun hh => ?_⟩
  have hw := hS (s+1) (by omega) j (by omega)
  simp only [path,move,footprint_eq (fun i hi => hS s hs i (show i < j+1 by omega) :
    ∀ i < j, path a s i = x i),hS s hs j (by omega),hh] at hw
  change x j + s + 1 = x j at hw
  omega

end Erdos332.Quota.Law.Fixed

import FixMarkers

/-! A final site belongs to all sufficiently large finite prefixes of
the tape. For a negative answer it suffices to see one absence after
the site index. -/
namespace Erdos332.Quota.Law.Fixed
set_option autoImplicit false

def asSet (l : List ℕ) : Set ℕ := {n | n ∈ l}
def roots (x : ℕ → ℕ) (k : ℕ) : Seed :=
  ⟨asSet (footprint x k),List.finite_toSet _⟩
def harvest (x : ℕ → ℕ) := ladder (roots x)

theorem as_extend (l : List ℕ) (i y : ℕ) :
    asSet (extend l i y) = plus (asSet l) y (gap i) := by
  ext n
  simp [asSet,extend,plus]

theorem root_step (x : ℕ → ℕ) : stepper (roots x) x := by
  intro i
  change asSet (footprint x (i+1)) = plus (asSet (footprint x i)) (x i) (gap i)
  rw [footprint_succ,as_extend]

theorem root_mono (x : ℕ → ℕ) : Monotone (roots x) := by
  apply monotone_nat_of_le_succ
  intro n
  change (roots x n).val ⊆ (roots x (n+1)).val
  rw [root_step x n]
  exact fun _ hh => Or.inl hh

theorem in_footprint (x : ℕ → ℕ) (n k : ℕ) :
    n ∈ footprint x k ↔ ∃ i < k, n = x i ∨ n = x i + gap i := by
  simp [footprint,List.mem_flatMap]

variable {x : ℕ → ℕ} {a : Alarm}

theorem roots_index (h : finalState a x) (j : ℕ) : j ≤ x j := by
  obtain ⟨S,hS⟩ := h j
  rw [← hS S le_rfl]
  exact from_index a S j

theorem harvest_full (h : finalState a x) : D_A (harvest x) = Set.univ :=
  ladder_full (root_step x) (roots_index h)

theorem short (h : finalState a x) (n : ℕ) :
    n ∈ harvest x ↔ n ∈ footprint x (n+1) := by
  refine ⟨?_,fun hn => ⟨n+1,hn⟩⟩
  rintro ⟨i,hi⟩
  obtain ⟨j,_,hj⟩ := (in_footprint x n i).mp hi
  have := roots_index h j
  exact (in_footprint ..).mpr ⟨j,by omega,hj⟩

theorem backwards (a : Alarm) (i n : ℕ) {s t : ℕ}
    (h : n ≤ s) (hg : s ≤ t) (ht : path a t i ≤ n) : path a s i = path a t i := by
  induction t,hg using Nat.le_induction with
  | base => rfl
  | succ t ht' ih =>
    have he := moves_right a t i
    have hh : path a (t+1) i = path a t i := by omega
    rw [hh] at ht ⊢
    exact ih ht

def absent (a : Alarm) (n t : ℕ) : Bool :=
  !((footprint (path a (t+n)) (n+1)).any (fun u => decide (n = u)))

theorem absent_iff (a : Alarm) (n t : ℕ) :
    absent a n t = true ↔ n ∉ footprint (path a (t+n)) (n+1) := by
  simp [absent,List.any_eq_false]
  exact ⟨fun h hn => h n hn rfl,fun hn x hx he => hn (he.symm ▸ hx)⟩

theorem deletion (h : finalState a x) (n : ℕ) :
    n ∉ harvest x ↔ ∃ t, absent a n t = true := by
  rw [short h]
  constructor
  · intro hn
    obtain ⟨S,hS⟩ := final_prefix h (n+1)
    refine ⟨S,(absent_iff ..).mpr ?_⟩
    rwa [footprint_eq (hS (S+n) (by omega))]
  rintro ⟨t,ht⟩ hh
  obtain ⟨i,hi,hu⟩ := (in_footprint ..).mp hh
  obtain ⟨U,hU⟩ := h i
  let v := U+t+n
  have he : path a v i = x i := hU _ (by unfold v;omega)
  have he' : path a (t+n) i = x i :=
    (backwards a i n (s := t+n) (by omega) (by unfold v;omega : t+n ≤ v) (by omega)).trans he
  exact (absent_iff ..).mp ht ((in_footprint ..).mpr ⟨i,hi,by rw [he'];exact hu⟩)

end Erdos332.Quota.Law.Fixed

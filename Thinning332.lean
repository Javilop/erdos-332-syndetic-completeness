import Online332

/-! Any nondecreasing unbounded lookahead suffices to split *every* input
into countably many disjoint subsets each preserving its entire D. Selection
is by priority, independently of whether D has bounded gaps. -/

noncomputable section
namespace Erdos332.Thinning

open Set Staircase
open scoped Classical
set_option autoImplicit false

/-- Request i asks for a pair of distance d i in colour c i. -/
def c (i : ℕ) := (Nat.unpair i).1
def d (i : ℕ) := (Nat.unpair (Nat.unpair i).2).1

theorem requests (v w N : ℕ) : ∃ i ≥ N, c i = v ∧ d i = w := by
  refine ⟨Nat.pair v (Nat.pair w N),?_,by simp [c],by simp [d]⟩
  exact (Nat.right_le_pair w N).trans (Nat.right_le_pair _ _)

/-- The cumulative inspection cost includes two units per request for counting. -/
def cost : ℕ → ℕ
  | 0 => d 0 + 2
  | i+1 => cost i + d (i+1) + (i+1) + 2

theorem count_le (i : ℕ) : 2*i+2 ≤ cost i := by
  induction i with
  | zero => rw [cost]; omega
  | succ i ih => rw [cost]; omega

theorem width_le (i : ℕ) : d i ≤ cost i := by
  cases i <;> rw [cost] <;> omega

theorem previous {i j : ℕ} (hj : j < i) : cost j + d i + i ≤ cost i := by
  have hm : Monotone cost := monotone_nat_of_le_succ (by intro n; change cost n ≤ cost n + d (n+1) + (n+1) + 2; omega)
  cases i with
  | zero => omega
  | succ i =>
    have := hm (show j ≤ i by omega)
    change cost j + d (i+1) + (i+1) ≤ cost i + d (i+1) + (i+1) + 2
    omega

private def first (p : ℕ → Prop) : Option ℕ :=
  if h : ∃ x, p x then some (Nat.find h) else none

private theorem first_eq (p : ℕ → Prop) (x : ℕ) :
    first p = some x ↔ p x ∧ ∀ z < x, ¬p z := by
  unfold first
  split
  · rename_i h
    exact Option.some.injEq _ _ |>.to_iff.trans (Nat.find_eq_iff h)
  · rename_i h
    exact ⟨(fun he => by cases he),fun hh => (h ⟨x,hh.1⟩).elim⟩

/-- Earlier reservations to the right of x+d i+i cannot interfere. -/
def Eligible (A : Set ℕ) (h : ℕ → ℕ) (i : ℕ)
    (prior : ∀ j, j < i → Option ℕ) (x : ℕ) : Prop :=
  cost i ≤ h x ∧ x ∈ A ∧ x+d i ∈ A ∧
  ∀ j (hj : j < i) p, p ≤ x+d i+i → prior j hj = some p → p+d j+i < x

def start (A : Set ℕ) (h : ℕ → ℕ) (i : ℕ) : Option ℕ :=
  first (Eligible A h i (fun j (_ : j < i) => start A h j))
termination_by i

def ready (A : Set ℕ) (h : ℕ → ℕ) (i : ℕ) :=
  Eligible A h i (fun j _ => start A h j)

theorem start_iff (A : Set ℕ) (h : ℕ → ℕ) (i x : ℕ) :
    start A h i = some x ↔ ready A h i x ∧ ∀ z < x, ¬ready A h i z := by
  rw [start]
  exact first_eq _ _

def Endpt (A : Set ℕ) (h : ℕ → ℕ) (i n : ℕ) : Prop :=
  ∃ x : ℕ, start A h i = some x ∧ (n = x ∨ n = x + d i)

def piece (A : Set ℕ) (h : ℕ → ℕ) (v : ℕ) : Set ℕ :=
  {n | ∃ i : ℕ, c i = v ∧ Endpt A h i n}

variable {A A' : Set ℕ} {h : ℕ → ℕ} {i j n m : ℕ}

theorem separated (hj : j < i) (hi : Endpt A h i n) (hj' : Endpt A h j m) :
    m+i < n ∨ n+i < m := by
  obtain ⟨x,hx,he⟩ := hi
  obtain ⟨y,hy,hf⟩ := hj'
  by_cases hl : y ≤ x+d i+i
  · have := ((start_iff A h i x).mp hx).1.2.2.2 j hj y hl hy
    omega
  · omega

theorem piece_disjoint (A : Set ℕ) (h : ℕ → ℕ) :
    Pairwise (fun i j => Disjoint (piece A h i) (piece A h j)) := by
  intro i j hij
  apply disjoint_left.mpr
  rintro n ⟨u,hu,he⟩ ⟨v,hv,hf⟩
  rcases lt_trichotomy u v with h'|h'|h'
  · have := separated h' hf he; omega
  · subst v; exact hij (hu.symm.trans hv)
  · have := separated h' he hf; omega

theorem piece_subset (A : Set ℕ) (h : ℕ → ℕ) (v : ℕ) : piece A h v ⊆ A := by
  rintro n ⟨i,_,x,hx,he⟩
  have hm := ((start_iff A h i x).mp hx).1
  rcases he with rfl|rfl
  · exact hm.2.1
  · exact hm.2.2.1

theorem same_start (i x : ℕ) (he : ∀ n ≤ x + cost i, n ∈ A ↔ n ∈ A') :
    start A h i = some x ↔ start A' h i = some x := by
  induction i using Nat.strong_induction_on generalizing x with
  | ind i ih =>
    have same (z : ℕ) (hz : z ≤ x) : ready A h i z ↔ ready A' h i z := by
      have hw := width_le i
      unfold ready Eligible
      rw [he z (by omega),he (z+d i) (by omega)]
      have hs (j : ℕ) (hj : j < i) (p : ℕ) (hp : p ≤ z+d i+i) :
          start A h j = some p ↔ start A' h j = some p := by
        have := previous hj
        exact ih j hj p (fun n hn => he n (by omega))
      exact and_congr_right (fun _ => and_congr_right (fun _ => and_congr_right
        (fun _ => ⟨fun H j hj p hp hx => H j hj p hp ((hs j hj p hp).mpr hx),
                   fun H j hj p hp hx => H j hj p hp ((hs j hj p hp).mp hx)⟩)))
    rw [start_iff,start_iff]
    exact and_congr (same x le_rfl) ⟨fun H z hz he' => H z hz ((same z hz.le).mpr he'),
        fun H z hz he' => H z hz ((same z hz.le).mp he')⟩

theorem piece_local_at (K : ℕ) (safe : ∀ x ≤ n, n-x ≤ h x → h x ≤ K)
    (he : ∀ k ≤ n+K, k ∈ A ↔ k ∈ A') (v : ℕ) :
    n ∈ piece A h v ↔ n ∈ piece A' h v := by
  have forward (X Y : Set ℕ) (ha : ∀ k ≤ n+K, k ∈ X ↔ k ∈ Y)
      (hm : n ∈ piece X h v) : n ∈ piece Y h v := by
    obtain ⟨i,hi,x,hx,hf⟩ := hm
    have hw := width_le i
    have hu := ((start_iff X h i x).mp hx).1.1
    have := safe x (by omega) (by omega)
    exact ⟨i,hi,x,(same_start i x (fun k hk => ha k (by omega))).mp hx,hf⟩
  exact ⟨forward A A' he,forward A' A (fun k hk => (he k hk).symm)⟩

theorem piece_local (hh : Monotone h) (he : ∀ k ≤ n+h n, k ∈ A ↔ k ∈ A') (v : ℕ) :
    n ∈ piece A h v ↔ n ∈ piece A' h v :=
  piece_local_at _ (fun _ hx _ => hh hx) he v

private theorem late_unsigned {z : ℤ} (hz : z ∈ D_A A) (N : ℕ) :
    ∃ x ≥ N, x ∈ A ∧ x+z.natAbs ∈ A := by
  obtain ⟨m,n,hm,hn,hm',hn',he⟩ := (mem_iff _ _).mp hz N
  by_cases hlo : n ≤ m
  · exact ⟨n,hn',hn,by rwa [show n+z.natAbs=m by omega]⟩
  · exact ⟨m,hm',hm,by rwa [show m+z.natAbs=n by omega]⟩

theorem fulfilled (hg : Grows h) {z : ℤ} (hz : z ∈ D_A A) (hi : d i = z.natAbs) :
    ∃ x, start A h i = some x := by
  let limit := fun j => (start A h j).getD 0 + d j + i
  obtain ⟨B,hB⟩ := ((finite_Iio i).image limit).bddAbove
  obtain ⟨N,hN⟩ := hg (cost i)
  obtain ⟨x,hx,hm,hn⟩ := late_unsigned hz (B+1+N)
  have ex : ∃ x, ready A h i x := by
    refine ⟨x,hN x (by omega),hm,by rwa [hi],fun j hj p _ hp => ?_⟩
    have : limit j ≤ B := hB ⟨j,hj,rfl⟩
    simp only [limit,hp,Option.getD_some] at this
    omega
  exact ⟨Nat.find ex,(start_iff _ _ _ _).mpr ⟨Nat.find_spec ex,fun _ => Nat.find_min ex⟩⟩

theorem preserves (A : Set ℕ) (hg : Grows h) (v : ℕ) :
    D_A (piece A h v) = D_A A := by
  ext z
  constructor
  · intro hz
    apply (mem_iff _ _).mpr
    intro N
    obtain ⟨x,y,hx,hy,hl,hr,he⟩ := (mem_iff _ _).mp hz N
    exact ⟨x,y,piece_subset _ _ _ hx,piece_subset _ _ _ hy,hl,hr,he⟩
  · intro hz
    apply (mem_iff _ _).mpr
    intro N
    obtain ⟨B,hB⟩ := ((finite_Iic N).image h).bddAbove
    obtain ⟨i,hi,hc,hd⟩ := requests v z.natAbs (B+1)
    obtain ⟨x,hx⟩ := fulfilled hg hz hd
    have hxl : N ≤ x := by
      by_contra! hlt
      have := ((start_iff A h i x).mp hx).1.1.trans (show h x ≤ B from hB ⟨x,hlt.le,rfl⟩)
      have := count_le i
      omega
    have h₁ : x ∈ piece A h v := ⟨i,hc,x,hx,Or.inl rfl⟩
    have h₂ : x+d i ∈ piece A h v := ⟨i,hc,x,hx,Or.inr rfl⟩
    by_cases hp : 0 ≤ z
    · exact ⟨_,_,h₂,h₁,by omega,hxl,by omega⟩
    · exact ⟨_,_,h₁,h₂,hxl,by omega,by omega⟩

end Erdos332.Thinning

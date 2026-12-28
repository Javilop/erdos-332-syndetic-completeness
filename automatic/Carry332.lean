import CellWindow

/-!
# Transferring differences across consecutive blocks

The input is a finite list of cells and a finite sequence of difference centres.
Consecutive centres have a specified pair of representations whose endpoint
offsets have bounded sum. The representation used to enter a centre may
differ from the representation used to leave it. The centres need not increase.

`finiteOfLoss` gives width `M + D`. The adjacent case `finite` gives width
`M + 3*C`. The recurrence theorems use chains of arbitrary reach in each tail.
The hypotheses include the cells and their linked representations.
The construction for a specific digit system lies outside this lemma.

Run `python3 -IBu automatic/replay.py` from the repository root.
-/

namespace Erdos332.Carry

/-- An integer coordinate occupied by a point of the tail of `A`. -/
def Chosen (A : Set ℕ) (N : ℕ) (x : ℤ) : Prop :=
  ∃ a ∈ A, N ≤ a ∧ (a : ℤ) = x

/-- The cells are indexed from 0 to `K`, the centres from 0 to `Q`, inclusively.
The two selected points may coincide. No conditions are imposed outside
these finite ranges. -/
structure Chain (A : Set ℕ) (N : ℕ) (M C S : ℤ) where
  K : ℕ
  Q : ℕ
  X : ℕ → ℤ
  f : ℕ → ℤ
  g : ℕ → ℤ
  z : ℕ → ℤ
  hM : 1 ≤ M
  hCS : C ≤ S
  hSC : S ≤ 2 * C
  bounds : ∀ i ≤ K, 0 ≤ f i ∧ f i ≤ C ∧ 0 ≤ g i ∧ g i ≤ C ∧ f i + g i ≤ S
  points : ∀ i ≤ K, Chosen A N (X i + f i) ∧ Chosen A N (X i + S - g i)
  start : z 0 = 0
  step : ∀ q < Q, z (q + 1) - z q ≤ M + 2 * S

variable {A : Set ℕ} {N : ℕ} {M C S D : ℤ}

/-- At each step select one representation of each centre. The sum of the
four offsets bounds the loss in passing from the old maximum to the new
minimum. A budget of at least `2*C` also covers moves within a centre. -/
structure Chain.Loss (p : Chain A N M C S) (D : ℤ) : Prop where
  budget : 2 * C ≤ D
  link : ∀ q < p.Q, ∃ i ≤ p.K, ∃ j ≤ p.K, ∃ u ≤ p.K, ∃ v ≤ p.K,
    p.X j - p.X i = p.z q ∧ p.X v - p.X u = p.z (q + 1) ∧
    p.g j + p.f i + p.f v + p.g u ≤ D

/-- In a linked pair of representations the positive index moves from
`j` to `j + 1`, so that two of the four offsets have sum at most `C`. -/
structure Chain.Adjacent (p : Chain A N M C S) : Prop where
  adjacent : ∀ j < p.K, p.g j + p.f (j + 1) ≤ C
  link : ∀ q < p.Q, ∃ i ≤ p.K, ∃ j < p.K, ∃ u ≤ p.K,
    p.X j - p.X i = p.z q ∧ p.X (j + 1) - p.X u = p.z (q + 1)

theorem Chain.Adjacent.loss {p : Chain A N M C S} (h : p.Adjacent) : p.Loss (3 * C) := by
  constructor
  · have cs := p.hCS
    have sc := p.hSC
    omega
  intro q hq
  obtain ⟨i,hi,j,hj,u,hu,e,e'⟩ := h.link q hq
  refine ⟨i,hi,j,hj.le,u,hu,j + 1,hj,e,e',?_⟩
  have bi := p.bounds i hi
  have bu := p.bounds u hu
  have adj := h.adjacent j hj
  omega

def Chain.left (p : Chain A N M C S) (i : ℕ) : ℤ := p.X i + p.f i

def Chain.right (p : Chain A N M C S) (i : ℕ) : ℤ := p.X i + S - p.g i

theorem Chain.Loss.positive {p : Chain A N M C S} (h : p.Loss D) : 0 < M + D := by
  have hm := p.hM
  have cs := p.hCS
  have sc := p.hSC
  have budget := h.budget
  omega

/-- If a window is missed, a difference below its upper endpoint must
lie strictly below its lower endpoint. -/
private theorem below {t x y W : ℤ}
    (miss : ¬ window A W.toNat N t)
    (hx : Chosen A N x) (hy : Chosen A N y)
    (h : x - y < t + W) : x - y < t := by
  by_contra hn
  obtain ⟨a,ha,haN,he⟩ := hx
  obtain ⟨b,hb,hbN,hf⟩ := hy
  exact miss ⟨a,b,ha,hb,haN,hbN,by omega,by omega⟩

/-- For a fixed pair, move from the minimum to the maximum difference
via the difference of the two left endpoints. Each move has length at most `S`. -/
private theorem samePair (p : Chain A N M C S) (budget : 2 * C ≤ D) {t : ℤ}
    (miss : ¬ window A (M + D).toNat N t)
    {i j : ℕ} (hi : i ≤ p.K) (hj : j ≤ p.K)
    (h : p.left j - p.right i < t + (M + D)) :
    p.right j - p.left i < t := by
  have h₀ := below miss (p.points j hj).1 (p.points i hi).2 h
  have bi := p.bounds i hi
  have bj := p.bounds j hj
  have sc := p.hSC
  have hm := p.hM
  have h₁ := below miss (p.points j hj).1 (p.points i hi).1 (by omega)
  unfold Chain.left Chain.right
  exact below miss (p.points j hj).2 (p.points i hi).1 (by omega)

/-- Switching representations at one centre costs at most `4*C - 2*S`.
This estimate compares the new minimum with the old maximum. -/
private theorem switchPair (p : Chain A N M C S) (budget : 2 * C ≤ D) {t : ℤ}
    (miss : ¬ window A (M + D).toNat N t)
    {i j u v : ℕ} (hi : i ≤ p.K) (hj : j ≤ p.K) (hu : u ≤ p.K) (hv : v ≤ p.K)
    (eq : p.X j - p.X i = p.X v - p.X u) (h : p.right j - p.left i < t) :
    p.right v - p.left u < t := by
  apply samePair p budget miss hu hv
  have bi := p.bounds i hi
  have bj := p.bounds j hj
  have bu := p.bounds u hu
  have bv := p.bounds v hv
  have cs := p.hCS
  have hm := p.hM
  unfold Chain.left Chain.right at h ⊢
  omega

/-- The selected representations of consecutive centres use the prescribed
offset budget. No lower bound on the centre increment is required. -/
private theorem nextPair (p : Chain A N M C S) (budget : 2 * C ≤ D) {t : ℤ}
    (miss : ¬ window A (M + D).toNat N t)
    {i j u v : ℕ} (hu : u ≤ p.K) (hv : v ≤ p.K)
    (step : (p.X v - p.X u) - (p.X j - p.X i) ≤ M + 2 * S)
    (cost : p.g j + p.f i + p.f v + p.g u ≤ D)
    (h : p.right j - p.left i < t) :
    p.right v - p.left u < t := by
  apply samePair p budget miss hu hv
  unfold Chain.left Chain.right at h ⊢
  omega

/-- If the window is missed, each centre has a representation for which
even the largest difference is below the target. Induction uses the given
order of the centres, independent of the order of their values. -/
private theorem propagate (p : Chain A N M C S) (loss : p.Loss D) {t : ℤ}
    (ht : 0 ≤ t) (miss : ¬ window A (M + D).toNat N t) (q : ℕ) (hq : q ≤ p.Q) :
    ∃ i ≤ p.K, ∃ j ≤ p.K, p.X j - p.X i = p.z q ∧ p.right j - p.left i < t := by
  induction q with
  | zero =>
    have h₀ := Nat.zero_le p.K
    refine ⟨0,h₀,0,h₀,by rw [p.start, sub_self],samePair p loss.budget miss h₀ h₀ ?_⟩
    have b := p.bounds 0 h₀
    have pos := loss.positive
    unfold Chain.left Chain.right
    omega
  | succ q ih =>
    obtain ⟨a,ha,b,hb,eab,h⟩ := ih (by omega)
    obtain ⟨i,hi,j,hj,u,hu,v,hv,eij,euv,cost⟩ := loss.link q hq
    have old := switchPair p loss.budget miss ha hb hi hj (eab.trans eij.symm) h
    refine ⟨u,hu,v,hv,euv,nextPair p loss.budget miss hu hv ?_ cost old⟩
    rw [euv, eij]
    exact p.step q hq

/-- The last maximum is at least `z Q + S - 2*C`. This yields a longer
interval than the conservative endpoint `z Q - 2*S` when `S` is positive. -/
theorem finiteOfLoss (p : Chain A N M C S) (loss : p.Loss D) {t : ℤ}
    (ht : 0 ≤ t) (last : t ≤ p.z p.Q + S - 2 * C) :
    window A (M + D).toNat N t := by
  by_contra miss
  obtain ⟨i,hi,j,hj,e,h⟩ := propagate p loss ht miss p.Q le_rfl
  have bi := p.bounds i hi
  have bj := p.bounds j hj
  unfold Chain.left Chain.right at h
  omega

/-- The adjacent case with the conservative terminal bound. -/
theorem finite (p : Chain A N M C S) (adj : p.Adjacent) {t : ℤ}
    (ht : 0 ≤ t) (last : t ≤ p.z p.Q - 2 * S) :
    window A (M + 3 * C).toNat N t := by
  have cs := p.hCS
  have sc := p.hSC
  exact finiteOfLoss p adj.loss ht (by omega)

/-- A window wholly to the left of zero reflects to one beginning at
`1 - t - W`, where `W = M + D`. A window crossing zero uses a diagonal. -/
theorem signedOfLoss (p : Chain A N M C S) (loss : p.Loss D) {t : ℤ}
    (last : (t.natAbs : ℤ) ≤ p.z p.Q - 2 * S) :
    window A (M + D).toNat N t := by
  have cs := p.hCS
  have sc := p.hSC
  have pos := loss.positive
  by_cases ht : 0 ≤ t
  · exact finiteOfLoss p loss ht (by omega)
  by_cases hz : 0 < t + (M + D)
  · obtain ⟨a,ha,hN,_⟩ := (p.points 0 (Nat.zero_le _)).1
    exact ⟨a,a,ha,ha,hN,hN,by omega,by omega⟩
  obtain ⟨a,b,ha,hb,hNa,hNb,hl,hr⟩ :=
    finiteOfLoss p loss (t := 1 - t - (M + D)) (by omega) (by omega)
  exact ⟨b,a,hb,ha,hNb,hNa,by omega,by omega⟩

/-- Adjacent transitions give the same width on both sides of zero. -/
theorem signed (p : Chain A N M C S) (adj : p.Adjacent) {t : ℤ}
    (last : (t.natAbs : ℤ) ≤ p.z p.Q - 2 * S) :
    window A (M + 3 * C).toNat N t :=
  signedOfLoss p adj.loss last

/-- Chains of arbitrary reach in every tail give the same window width
for recurrent differences. The span `S` may vary with both cutoffs. -/
theorem recurrentOfLoss
    (data : ∀ N T : ℕ, ∃ (S : ℤ) (p : Chain A N M C S),
      p.Loss D ∧ (T : ℤ) ≤ p.z p.Q - 2 * S) :
    0 < M + D ∧ ∀ t : ℤ, ∃ d ∈ D_A A, t ≤ d ∧ d < t + (M + D) := by
  obtain ⟨_,_,loss,_⟩ := data 0 0
  have pos := loss.positive
  have windows : ∀ (N : ℕ) (t : ℤ), window A (M + D).toNat N t := by
    intro N t
    obtain ⟨_,p,hp,h⟩ := data N t.natAbs
    exact signedOfLoss p hp h
  refine ⟨pos,fun t => ?_⟩
  obtain ⟨d,hd,hl,hr⟩ := CellWindow.recurrent windows t
  exact ⟨d,hd,hl,by omega⟩

/-- With adjacent transitions the recurrent window has width `M + 3*C`. -/
theorem recurrent
    (data : ∀ N T : ℕ, ∃ (S : ℤ) (p : Chain A N M C S),
      p.Adjacent ∧ (T : ℤ) ≤ p.z p.Q - 2 * S) :
    0 < M + 3 * C ∧ ∀ t : ℤ, ∃ d ∈ D_A A, t ≤ d ∧ d < t + (M + 3 * C) := by
  apply recurrentOfLoss (C := C)
  intro N T
  obtain ⟨S,p,adj,h⟩ := data N T
  exact ⟨S,p,adj.loss,h⟩

#print axioms Chain.Adjacent.loss
#print axioms Chain.Loss.positive
#print axioms below
#print axioms samePair
#print axioms switchPair
#print axioms nextPair
#print axioms propagate
#print axioms finiteOfLoss
#print axioms finite
#print axioms signedOfLoss
#print axioms signed
#print axioms recurrentOfLoss
#print axioms recurrent

end Erdos332.Carry

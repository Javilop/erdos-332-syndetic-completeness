import CantorDefs
import CantorDigits
import Carry332

/-!
# Upper bound for the ternary Cantor sequence

One application of `Hits` provides a common translation for a finite collection
of dyadic blocks of ranks. We track the number of skipped ranks at each end
of a block. Across a block boundary their sum is less than `k`. The digit
identities convert these counts to distances in the translated set.
-/

namespace Erdos332.Cantor

variable {A : Set ℕ} {k H L : ℕ}

/-- The first and last selected ranks in `[b, b + H)` leave gaps of `l` and
`r` ranks at the two ends of the interval. -/
private structure Ends (P : ℕ → Prop) (b H k l r : ℕ) : Prop where
  left : l < k
  right : r < k
  ordered : l + r < H
  first : P (b + l)
  last : P (b + (H - 1 - r))
  outer : ∀ j, b ≤ j → j < b + H → P j → b + l ≤ j ∧ j < b + H - r

private theorem endsExist {P : ℕ → Prop} (hk : 0 < k) (hkH : k ≤ H)
    (hit : ∀ n : ℕ, n + k ≤ L → ∃ j, n ≤ j ∧ j < n + k ∧ P j)
    (b : ℕ) (hb : b + H ≤ L) :
    ∃ l r, Ends P b H k l r := by
  classical
  obtain ⟨x,hx,hx',px⟩ := hit b (by omega)
  obtain ⟨y,hy,hy',py⟩ := hit (b + H - k) (by omega)
  have ex : ∃ l, P (b + l) := ⟨x - b,by rwa [Nat.add_sub_of_le hx]⟩
  have ey : ∃ r, P (b + (H - 1 - r)) := by
    refine ⟨b + H - 1 - y,?_⟩
    rwa [show b + (H - 1 - (b + H - 1 - y)) = y by omega]
  have outer : ∀ j, b ≤ j → j < b + H → P j →
      b + Nat.find ex ≤ j ∧ j < b + H - Nat.find ey := by
    intro j hj hj' pj
    have hl := Nat.find_min' ex (m := j - b) (by rwa [Nat.add_sub_of_le hj])
    have hr := Nat.find_min' ey (m := b + H - 1 - j)
      (by rwa [show b + (H - 1 - (b + H - 1 - j)) = j by omega])
    omega
  have left := (outer x hx (by omega) px).1
  have right := (outer y (by omega) (by omega) py).2
  have ordered := (outer (b + Nat.find ex) (by omega) (by omega) (Nat.find_spec ex)).2
  exact ⟨Nat.find ex,Nat.find ey,⟨by omega,by omega,by omega,
    Nat.find_spec ex,Nat.find_spec ey,outer⟩⟩

/-- The window starting just after the final hit in the old block must
reach the first hit in the next block. -/
private theorem cross {P : ℕ → Prop} {b l r l' r' : ℕ}
    (hkH : k ≤ H) (hit : ∀ n : ℕ, n + k ≤ L → ∃ j, n ≤ j ∧ j < n + k ∧ P j)
    (hb : b + H + H ≤ L)
    (old : Ends P b H k l r) (next : Ends P (b + H) H k l' r') :
    r + l' < k := by
  have hr := old.right
  obtain ⟨j,hj,hj',pj⟩ := hit (b + H - r) (by omega)
  by_cases side : j < b + H
  · have := (old.outer j (by omega) side pj).2
    omega
  have := (next.outer j (by omega) (by omega) pj).1
  omega

/-- All blocks use the same translation, including the two blocks on
either side of every boundary. -/
private theorem selectBlocks (hk : 0 < k) (h : Hits A k) (hkH : k ≤ H) (N K : ℕ) :
    ∃ (t : ℕ) (l r : ℕ → ℕ),
      (∀ i ≤ K, Ends (fun j => t + e j ∈ A) (H * (N + i)) H k (l i) (r i)) ∧
      (∀ i < K, r i + l (i + 1) < k) := by
  let L := H * (N + (K + 1))
  obtain ⟨t,hit⟩ := h L
  let P := fun j => t + e j ∈ A
  let b := fun i => H * (N + i)
  have succ (i : ℕ) : b (i + 1) = b i + H := by
    unfold b
    rw [← Nat.add_assoc, Nat.mul_succ]
  have bound (i : ℕ) (hi : i ≤ K) : b i + H ≤ L := by
    rw [← succ]
    exact Nat.mul_le_mul_left H (by omega)
  have choose : ∀ i, ∃ p : ℕ × ℕ, i ≤ K → Ends P (b i) H k p.1 p.2 := by
    intro i
    by_cases hi : i ≤ K
    · obtain ⟨l,r,he⟩ := endsExist hk hkH hit (b i) (bound i hi)
      exact ⟨(l,r),fun _ => he⟩
    exact ⟨(0,0),fun h' => (hi h').elim⟩
  obtain ⟨p,hp⟩ := Classical.skolem.mp choose
  refine ⟨t,fun i => (p i).1,fun i => (p i).2,hp,?_⟩
  intro i hi
  have next := hp (i + 1) hi
  have hb := bound (i + 1) hi
  rw [succ] at next hb
  exact cross hkH hit hb (hp i hi.le) next

/-- A finite family of consecutive differences can be witnessed using
one common upper bound on the cell indices. We start the indices at `N`
so the chosen points always belong to the requested tail. -/
private theorem boundLinks (N Q : ℕ) :
    ∃ K : ℕ, ∀ q < Q, ∃ i ≤ K, ∃ j < K, ∃ u ≤ K,
      e (N + j) = e (N + i) + q ∧ e (N + (j + 1)) = e (N + u) + (q + 1) := by
  induction Q with
  | zero => exact ⟨0,fun _ h => (Nat.not_lt_zero _ h).elim⟩
  | succ Q ih =>
    obtain ⟨K,old⟩ := ih
    obtain ⟨a,b,c,ha,hb,hc,e₁,e₂⟩ := e_carry Q N
    refine ⟨K + a + b + c + 1,?_⟩
    intro q hq
    by_cases h : q < Q
    · obtain ⟨i,hi,j,hj,u,hu,e,e'⟩ := old q h
      exact ⟨i,by omega,j,by omega,u,by omega,e,e'⟩
    have eq : q = Q := by omega
    subst q
    refine ⟨a-N,by omega,b-N,by omega,c-N,by omega,?_⟩
    rw [← Nat.add_assoc N (b-N) 1, Nat.add_sub_of_le ha,
      Nat.add_sub_of_le hb, Nat.add_sub_of_le hc]
    exact ⟨e₁,e₂⟩

/-- At scale `s`, the distance of the last selected point from the
right endpoint of its cell is exactly `e r` by complementation. -/
private theorem endpoints {s N i t l r : ℕ}
    (ends : Ends (fun j => t + e j ∈ A) (2^s * (N + i)) (2^s) k l r) :
    Carry.Chosen A N (((t + 3^s * e (N + i) : ℕ) : ℤ) + e l) ∧
    Carry.Chosen A N (((t + 3^s * e (N + i) : ℕ) : ℤ) + e (2^s - 1) - e r) := by
  have ord := ends.ordered
  have left : t + e (2^s * (N + i) + l) ∈ A := ends.first
  have right : t + e (2^s * (N + i) + (2^s - 1 - r)) ∈ A := ends.last
  rw [e_block s (N + i) l (by omega)] at left
  rw [e_block s (N + i) (2^s - 1 - r) (by omega)] at right
  have mirror := e_mirror s r (by omega)
  have tail := e_ge (N + i)
  have pw : 0 < 3^s := Nat.pow_pos (by decide)
  have scale := Nat.le_mul_of_pos_left (e (N + i)) pw
  exact ⟨⟨_,left,by omega,by omega⟩,⟨_,right,by omega,by omega⟩⟩

/-- Superadditivity converts a bound on the total number of skipped
ranks into the corresponding bound for the sum of endpoint distances. -/
private theorem sum_bound {l r h : ℕ} (hgap : l + r < h) : e l + e r ≤ e (h - 1) :=
  (e_super l r).trans (e_mono (by omega))

private theorem scaled {a b q : ℕ} (t W : ℕ) (eq : a = b + q) :
    ((t + W * a : ℕ) : ℤ) - ((t + W * b : ℕ) : ℤ) = ((W * q : ℕ) : ℤ) := by
  rw [eq, Nat.mul_add]
  omega

/-- Build one finite chain of any prescribed reach in any prescribed tail. -/
private theorem chain (hk : 0 < k) (h : Hits A k) (N T : ℕ) :
    ∃ (S : ℤ) (p : Carry.Chain A N 1 (e (k - 1)) S),
      p.Adjacent ∧ (T : ℤ) ≤ p.z p.Q - 2 * S := by
  obtain ⟨s,hkH,hSC⟩ := e_scale k hk
  let S := e (2^s - 1)
  let W : ℕ := 3^s
  let Q := T + 2 * S
  have hCS : e (k - 1) ≤ S := e_mono (Nat.sub_le_sub_right hkH 1)
  have size : 2 * S + 1 = W := e_whole s
  change S ≤ 2 * e (k - 1) at hSC
  obtain ⟨K,links⟩ := boundLinks N Q
  obtain ⟨t,l,r,ends,gaps⟩ := selectBlocks hk h hkH N K
  let p : Carry.Chain A N 1 (e (k - 1)) S := {
    K := K
    Q := Q
    X := fun i => ((t + W * e (N + i) : ℕ) : ℤ)
    f := fun i => e (l i)
    g := fun i => e (r i)
    z := fun q => ((W * q : ℕ) : ℤ)
    hM := le_rfl
    hCS := by omega
    hSC := by omega
    bounds := by
      intro i hi
      have hl := e_mono (Nat.le_sub_one_of_lt (ends i hi).left)
      have hr := e_mono (Nat.le_sub_one_of_lt (ends i hi).right)
      have both : e (l i) + e (r i) ≤ S := sum_bound (ends i hi).ordered
      exact ⟨by omega,by omega,by omega,by omega,by omega⟩
    points := fun i hi => endpoints (ends i hi)
    start := by simp
    step := by
      intro q _
      rw [Nat.mul_succ]
      omega
  }
  refine ⟨S,p,⟨?_,?_⟩,?_⟩
  · intro j hj
    change (e (r j) : ℤ) + e (l (j + 1)) ≤ e (k - 1)
    have := sum_bound (gaps j hj)
    omega
  · intro q hq
    obtain ⟨i,hi,j,hj,u,hu,e₁,e₂⟩ := links q hq
    exact ⟨i,hi,j,hj,u,hu,scaled t W e₁,scaled t W e₂⟩
  · change (T : ℤ) ≤ ((W * Q : ℕ) : ℤ) - 2 * (S : ℤ)
    have := Nat.le_mul_of_pos_left Q (show 0 < W by omega)
    unfold Q at *
    omega

/-- Suppose every finite prefix of the Cantor sequence has a translate
in which each run of `k` consecutive terms meets `A`. Every interval of
`1 + 3 * e (k - 1)` integers then contains a recurrent difference of `A`. -/
theorem upper {A : Set ℕ} {k : ℕ} (hk : 0 < k) (h : Hits A k) :
    Width A (1 + 3 * e (k - 1)) := by
  intro t
  obtain ⟨d,hd,hl,hr⟩ := (Carry.recurrent (chain hk h)).2 t
  exact ⟨d,hd,hl,by omega⟩

#print axioms endsExist
#print axioms cross
#print axioms selectBlocks
#print axioms boundLinks
#print axioms endpoints
#print axioms sum_bound
#print axioms scaled
#print axioms chain
#print axioms upper

end Erdos332.Cantor

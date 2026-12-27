import PowerBase

/-! # Continuous labels for the two power branches

Even slots always print 1. An odd slot indexes (m,n,r), testing x(m,n).
In an active slot the proposed label is 2^(k*m) times an odd number.
The cutoff on r makes every individual bit usable only finitely often.
Inactive and oversize slots print their own index plus one.
-/
noncomputable section
namespace Erdos332.Power
open Set
open scoped Classical

def oddLabel (k m r : ℕ) := 2 ^ (k*m) * (2*r+1)

def stream (k : ℕ) (x : MatrixBits) (i : ℕ) : ℕ :=
  if i % 2 = 0 then 1
  else if live x (i/2) ∧ oddLabel k (loc (i/2)).1 (mulIdx (i/2)) ≤ i+1 then
    oddLabel k (loc (i/2)).1 (mulIdx (i/2))
  else i+1

theorem stream_continuous (k : ℕ) : Continuous (stream k) := by
  apply continuous_pi
  intro i
  let g (b : Bool) : ℕ := stream k (fun _ => b) i
  have hg : Continuous g := continuous_of_discreteTopology
  have he : (fun x => stream k x i) = g ∘ fun x : MatrixBits => x (loc (i/2)) := by
    funext x
    have e : live x (i/2) = live (fun _ => x (loc (i/2))) (i/2) := rfl
    simp only [Function.comp_apply,g,stream,e]
  rw [he]
  exact hg.comp (continuous_apply _)

theorem stream_admissible (k : ℕ) (x : MatrixBits) : admissible (stream k x) := by
  intro i
  unfold stream
  split
  · omega
  split
  · rename_i h
    refine ⟨?_,h.2⟩
    unfold oddLabel
    exact Nat.succ_le_of_lt (by positivity)
  · omega

theorem stream_one (k : ℕ) (x : MatrixBits) : returns (stream k x) 1 :=
  fun N => ⟨2*N, by omega, by simp [stream]⟩

theorem stream_odd (k : ℕ) {x : MatrixBits} {m : ℕ} (hm : frequent x m) (r : ℕ) :
    returns (stream k x) (oddLabel k m r) := by
  intro N
  obtain ⟨n,hn,hx⟩ := hm (N + oddLabel k m r + r)
  let j := encode m n r
  have hj : n ≤ j := le_trans (Nat.right_le_pair m n) (Nat.left_le_pair _ _)
  have he : (2*j+1)/2 = j := by omega
  have hs : (2*j+1)%2 ≠ 0 := by omega
  have ha : live x j := by
    unfold live j
    rw [loc_encode,mul_encode]
    exact ⟨by omega,hx⟩
  refine ⟨2*j+1, by omega, ?_⟩
  unfold stream
  rw [ite_eq_right hs,he]
  have hw : oddLabel k (loc j).1 (mulIdx j) = oddLabel k m r := by simp [j]
  rw [hw,ite_eq_left ⟨ha,by omega⟩]

private theorem pair_bound {a b c d : ℕ} (h : a ≤ c) (k : b ≤ d) :
    Nat.pair a b ≤ Nat.pair c d := by
  apply le_trans (b := Nat.pair c b)
  · rcases h.eq_or_lt with he|hl
    · exact le_of_eq (by rw [he])
    · exact (Nat.pair_lt_pair_left b hl).le
  · rcases k.eq_or_lt with he|hl
    · exact le_of_eq (by rw [he])
    · exact (Nat.pair_lt_pair_right c hl).le

/-- A fixed returning label bounds every column index that can print it.
Taking a common cutoff over those columns rules out spurious returns. -/
theorem stream_returns {k : ℕ} (hk : 1 ≤ k) (x : MatrixBits) (a : ℕ) :
    returns (stream k x) a ↔ a = 1 ∨ ∃ m, frequent x m ∧ ∃ r, a = oddLabel k m r := by
  constructor
  · intro h
    by_cases h1 : a = 1
    · exact Or.inl h1
    right
    by_contra hn
    have cutoff : ∀ m : ℕ, ∃ B, ∀ n ≥ B, x (m,n) = true → ∀ r, a ≠ oddLabel k m r := by
      intro m
      by_cases hm : frequent x m
      · exact ⟨0,fun _ _ _ r he => hn ⟨m,hm,r,he⟩⟩
      unfold frequent at hm
      push Not at hm
      obtain ⟨B,hB⟩ := hm
      exact ⟨B,fun n hnb hx => (hB n hnb hx).elim⟩
    choose B hB using cutoff
    obtain ⟨b,hb⟩ := ((finite_Iic a).image B).bddAbove
    obtain ⟨i,hi,he⟩ := h (2*encode a b b + a + 2)
    unfold stream at he
    split at he
    · exact h1 he.symm
    split at he
    · rename_i hs
      let j := i/2
      have hm : (loc j).1 ≤ a := by
        rw [← he]
        exact (Nat.le_mul_of_pos_left _ hk).trans
          (Nat.lt_two_pow_self.le.trans (Nat.le_mul_of_pos_right _ (by omega)))
      have bn : B (loc j).1 ≤ b := hb ⟨_,hm,rfl⟩
      have hbit : x ((loc j).1,(loc j).2) = true := hs.1.2
      have hn' : (loc j).2 ≤ b := by
        by_contra! hgt
        exact hB _ _ (bn.trans hgt.le) hbit (mulIdx j) he.symm
      have hj : j ≤ encode a b b := by
        rw [← enc_loc j]
        exact pair_bound (pair_bound hm hn') (hs.1.1.trans hn')
      unfold j at hj
      omega
    · omega
  · rintro (rfl | ⟨m,hm,r,rfl⟩)
    · exact stream_one k x
    · exact stream_odd k hm r

/-- If every column is finite then the only returning label is 1. -/
theorem stream_negative {k : ℕ} (hk : 1 ≤ k) {x : MatrixBits} (hx : x ∉ S₃) :
    hull k (stream k x) = {z : ℤ | z = 0 ∨ ∃ t : ℕ, 1 ≤ t ∧ z.natAbs = t^k} := by
  ext z
  constructor
  · rintro (hz | ⟨t,a,ht,ha,he⟩)
    · exact Or.inl hz
    rcases (stream_returns hk x a).mp ha with rfl | ⟨m,hm,_⟩
    · exact Or.inr ⟨t,ht,by simpa using he⟩
    · exact (hx ⟨m,hm⟩).elim
  · rintro (hz | ⟨t,ht,he⟩)
    · exact Or.inl hz
    exact Or.inr ⟨t,1,ht,stream_one k x,by simpa using he⟩

theorem powers_grow {k : ℕ} (hk : 2 ≤ k) (M : ℕ) :
    M^k + (M+1) ≤ (M+1)^k := by
  obtain ⟨l,rfl⟩ : ∃ l, k = l+1 := ⟨k-1,by omega⟩
  have ha := Nat.pow_le_pow_left (Nat.le_succ M) l
  have hb : (M+1)^1 ≤ (M+1)^l := Nat.pow_le_pow_right (by omega) (by omega)
  rw [pow_one] at hb
  rw [pow_succ,pow_succ (M+1),mul_add,mul_one]
  exact Nat.add_le_add (Nat.mul_le_mul_right M ha) hb

theorem powers_not_bounded {k : ℕ} (hk : 2 ≤ k) :
    ¬HasBoundedGaps {z : ℤ | z = 0 ∨ ∃ t : ℕ, 1 ≤ t ∧ z.natAbs = t^k} := by
  rintro ⟨M,_,h⟩
  obtain ⟨z,hz,hl,hu⟩ := h (↑(M^k : ℕ) + 1)
  rcases hz with h₀ | ⟨t,_,he⟩
  · omega
  rcases le_or_gt t M with hle | hgt
  · have := Nat.pow_le_pow_left hle k
    omega
  · have := (powers_grow hk M).trans (Nat.pow_le_pow_left hgt k)
    omega

/-- A frequent column gives the whole coset of odd multiples of 2^(k*m).
The absolute value in the hull handles positive and negative multipliers. -/
theorem stream_coset (k : ℕ) {x : MatrixBits} {m : ℕ} (hm : frequent x m) (b : ℤ) :
    (↑(2 ^ (k*m) : ℕ) * (2*b+1) : ℤ) ∈ hull k (stream k x) := by
  obtain ⟨r,hr⟩ : ∃ r : ℕ, (2*b+1).natAbs = 2*r+1 := by
    by_cases h : 0 ≤ b
    · exact ⟨b.toNat,by omega⟩
    · exact ⟨(-b-1).toNat,by omega⟩
  refine Or.inr ⟨1,oddLabel k m r,le_rfl,stream_odd k hm r,?_⟩
  rw [Int.natAbs_mul,hr,one_pow,one_mul]
  simp [oddLabel]

/-- Every length-2q integer window meets the odd multiples of q. -/
theorem odd_coset_bounded {q : ℕ} (hq : 0 < q) {S : Set ℤ}
    (h : ∀ b : ℤ, (q : ℤ) * (2*b+1) ∈ S) :
    ∀ z : ℤ, ∃ d ∈ S, z ≤ d ∧ d < z + ↑(2*q : ℕ) := by
  intro z
  let L : ℤ := 2*q
  have hp : 0 < L := by unfold L; omega
  let y := z - q - 1
  have h₁ := Int.emod_nonneg y hp.ne'
  have h₂ := Int.emod_lt_of_pos y hp
  have h₃ := Int.emod_add_mul_ediv y L
  refine ⟨_,h (y / L + 1),?_⟩
  have he : (q : ℤ) * (2 * (y / L + 1) + 1) = L * (y / L) + L + q := by
    unfold L
    ring
  rw [he]
  have hy : z = y + q + 1 := by unfold y; omega
  have hl : L = ↑(2*q : ℕ) := by unfold L; omega
  omega

theorem stream_positive (k : ℕ) {x : MatrixBits} {m : ℕ} (hm : frequent x m) :
    HasBoundedGaps (hull k (stream k x)) :=
  ⟨2 * 2^(k*m), by positivity, odd_coset_bounded (by positivity) (stream_coset k hm)⟩

theorem stream_iff {k : ℕ} (hk : 2 ≤ k) (x : MatrixBits) :
    HasBoundedGaps (hull k (stream k x)) ↔ x ∈ S₃ := by
  constructor
  · intro h
    by_contra hn
    rw [stream_negative (by omega) hn] at h
    exact powers_not_bounded hk h
  · rintro ⟨m,hm⟩
    exact stream_positive k (m := m) hm

theorem matrix_labels {k : ℕ} (hk : 3 ≤ k) :
    ∃ d : MatrixBits → ℕ → ℕ, Continuous d ∧ ∀ x, admissible (d x) ∧
      returns (d x) 1 ∧ (HasBoundedGaps (hull k (d x)) ↔ x ∈ S₃) :=
  ⟨stream k,stream_continuous k,fun x =>
    ⟨stream_admissible k x,stream_one k x,stream_iff (by omega) x⟩⟩

theorem sigma_labels {k : ℕ} (hk : 3 ≤ k) {P : Set Tape} (hp : SigmaThree P) :
    ∃ d : Tape → ℕ → ℕ, Continuous d ∧ ∀ x, admissible (d x) ∧
      returns (d x) 1 ∧ (HasBoundedGaps (hull k (d x)) ↔ x ∈ P) := by
  obtain ⟨f,hf,h⟩ := universal hp (fun _ => 0)
  obtain ⟨d,hd,hx⟩ := matrix_labels hk
  exact ⟨d ∘ f,hd.comp hf,fun x =>
    ⟨(hx (f x)).1,(hx (f x)).2.1,(hx (f x)).2.2.trans (h x).1⟩⟩

end Erdos332.Power

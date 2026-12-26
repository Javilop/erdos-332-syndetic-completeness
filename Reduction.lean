import Pairs

namespace Erdos332
open Set
open scoped Classical

def frequent (x : MatrixBits) (m : ℕ) := ∀ N, ∃ n ≥ N, x (m,n) = true

private theorem pair_mono {a b c d : ℕ} (h : a ≤ c) (k : b ≤ d) :
    Nat.pair a b ≤ Nat.pair c d := by
  apply le_trans (b := Nat.pair c b)
  · rcases h.eq_or_lt with he|hl
    · exact le_of_eq (by rw [he])
    · exact (Nat.pair_lt_pair_left b hl).le
  · rcases k.eq_or_lt with he|hl
    · exact le_of_eq (by rw [he])
    · exact (Nat.pair_lt_pair_right c hl).le

theorem finite_columns {x : MatrixBits} (h : x ∉ S₃) (p : ℕ → ℕ) :
    D_A (ones (output p x)) ⊆ {0} := by
  have bnd : ∀ m : ℕ, ∃ N, ∀ n ≥ N, x (m,n) ≠ true := by
    intro m
    by_contra! h'
    exact h ⟨m,h'⟩
  intro d hd
  change d = 0
  by_contra hne
  choose B hB using bnd
  obtain ⟨b,hb⟩ := ((finite_Iic d.natAbs).image B).bddAbove
  obtain ⟨i,hi,⟨hr,hx⟩,he⟩ := recurrent_slot hd hne (encode d.natAbs b b + 1)
  have hm : (loc i).1 ≤ d.natAbs := by
    rw [he]
    exact Nat.lt_two_pow_self.le.trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
  have bn : B (loc i).1 ≤ b := hb ⟨_,hm,rfl⟩
  have hn : (loc i).2 ≤ b := by
    by_contra! hn
    exact hB (loc i).1 (loc i).2 (bn.trans hn.le) hx
  have le : i ≤ encode d.natAbs b b := by
    rw [← enc_loc i]
    exact pair_mono (pair_mono hm hn) (hr.trans hn)
  omega

theorem multiples {x : MatrixBits} {m : ℕ} (h : frequent x m)
    (p : ℕ → ℕ) {d : ℤ} (hne : d ≠ 0) (hd : (2^m : ℤ) ∣ d) :
    d ∈ D_A (ones (output p x)) := by
  obtain ⟨k,hk⟩ := hd
  have he : d.natAbs = 2^m * k.natAbs := by
    rw [hk,Int.natAbs_mul]
    simp
  have hpos : 0 < k.natAbs := Int.natAbs_pos.mpr (by rintro rfl; simp at hk; contradiction)
  let r := k.natAbs - 1
  have hr : r + 1 = k.natAbs := Nat.sub_add_cancel hpos
  apply (mem_iff _ _).mpr
  intro N
  obtain ⟨n,hn,hx⟩ := h (max N r)
  let i := encode m n r
  have ni : n ≤ i := le_trans (Nat.right_le_pair m n) (Nat.left_le_pair _ _)
  have lo : N ≤ start p i := le_trans (le_trans ((le_max_left _ _).trans hn) ni) (start_ge p i).1
  have act : live x i := by
    unfold live i
    rw [loc_encode,mul_encode]
    exact ⟨(le_max_right _ _).trans hn,hx⟩
  have hw : width i = d.natAbs := by
    simp [width,i,hr,he]
  have ha : start p i ∈ ones (output p x) := mem_out.mpr ⟨i,Or.inl rfl,act⟩
  have hb : start p i + width i ∈ ones (output p x) := mem_out.mpr ⟨i,Or.inr rfl,act⟩
  by_cases hs : 0 < d
  · exact ⟨_,_,hb,ha,by omega,lo,by omega⟩
  · exact ⟨_,_,ha,hb,lo,by omega,by omega⟩

theorem gaps_of_multiples {S : Set ℤ} {q : ℕ} (hq : 0 < q)
    (h : ∀ d : ℤ, d ≠ 0 → (q : ℤ) ∣ d → d ∈ S) : HasBoundedGaps S := by
  refine ⟨q+q+1,by omega,fun z => ?_⟩
  have hp : (0 : ℤ) < q := by omega
  have h₁ := Int.emod_nonneg z hp.ne'
  have h₂ := Int.emod_lt_of_pos z hp
  have h₃ := Int.emod_add_mul_ediv z q
  have h₄ : (q : ℤ) ∣ z - z % q + q := ⟨z / q + 1,by rw [mul_add,mul_one]; omega⟩
  by_cases hz : z - z % q + q = 0
  · exact ⟨q,h _ hp.ne' dvd_rfl,by omega,by omega⟩
  · exact ⟨_,h _ hz h₄,by omega,by omega⟩

theorem reduction (p : ℕ → ℕ) (x : MatrixBits) :
    output p x ∈ locus ↔ x ∈ S₃ := by
  constructor
  · rintro ⟨M,_,h⟩
    by_contra hn
    obtain ⟨d,hd,hl,_⟩ := h 1
    have : d = 0 := finite_columns hn p hd
    omega
  · rintro ⟨m,hm⟩
    apply gaps_of_multiples (q := 2^m) (by exact Nat.pow_pos (by decide))
    intro d hne hd
    apply multiples (m := m) hm p hne
    simpa using hd

theorem continuous_reduction (p : ℕ → ℕ) :
    Continuous (output p) ∧ output p ⁻¹' locus = S₃ :=
  ⟨continuous_output p, Set.ext fun x => reduction p x⟩

end Erdos332

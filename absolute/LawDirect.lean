import LawWidth

/-! No quantified reference in the condition. Positive excess above
one half at infinitely many dates suffices, with a matching converse. -/
namespace Erdos332.Quota.Law
set_option autoImplicit false

def majorityAt (R : ℕ → Panel) (a : Tape) :=
  ∃ p, 0 < p ∧ scores R a p

def erdos_332.answer (A : Set ℕ) : Prop :=
  majorityAt (board (tape A)) (tape A)

theorem transferred (b : Tape) (B : Set ℕ) :
    majorityAt (output b) (tape B) → HasBoundedGaps (D_A B) := by
  rintro ⟨p,hp,h⟩
  exact ⟨p,hp,sound (tape_reads B) b hp (move_free hp h)⟩

theorem erdos_332 (A : Set ℕ) : erdos_332.answer A → HasBoundedGaps (D_A A) :=
  transferred _ A

theorem direct (A : Set ℕ) :
    erdos_332.answer A ↔ HasBoundedGaps (D_A A) := by
  refine ⟨erdos_332 A,?_⟩
  rintro ⟨m,hm,hw⟩
  exact ⟨m,hm,(sharp (tape_reads A) hm).1.mpr hw⟩

theorem agnostic {a : Tape} {B : Set ℕ} (ha : reads a B) {m : ℕ} (hm : 0 < m) :
    (∃ b : Tape, clears (output b) a m) ↔ scores (board a) a m := by
  refine ⟨?_,fun h => ⟨readBit a,move_free hm h⟩⟩
  rintro ⟨b,h⟩
  exact (sharp ha hm).1.mpr (sound ha _ hm h)

def padded (A : Set ℕ) (b : ℕ) : Set ℕ :=
  {u | ∃ x ∈ A, u ≤ x ∧ x ≤ u+b}

theorem unpad {A : Set ℕ} {m b : ℕ} (h : exactWidth (padded A b) m) :
    exactWidth A (m+2*b) := by
  intro z
  by_contra hn
  let T := Set.Ico z (z+(↑(m+2*b) : ℤ))
  have small : ∀ d ∈ T, (witnesses A d).Finite := by
    intro d hd
    by_contra hi
    exact hn ⟨d,hi,hd.1,hd.2⟩
  obtain ⟨C,hC⟩ := (((Set.finite_Ico z (z+(↑(m+2*b) : ℤ))).biUnion small).image Prod.fst).bddAbove
  obtain ⟨d,hd,hl,hr⟩ := h (z+b)
  obtain ⟨x,y,⟨u,hu,hx1,hx2⟩,⟨v,hv,hy1,hy2⟩,hc,_,he⟩ := (mem_iff _ _).mp hd (C+1)
  have ht : (u : ℤ)-v ∈ T := ⟨by omega,by omega⟩
  have : u ≤ C := hC ⟨(u,v),Set.mem_biUnion ht (show (u,v) ∈ witnesses A ((u : ℤ)-v)
    from ⟨hu,hv,rfl⟩),rfl⟩
  omega

theorem robust (b : Tape) {B : Set ℕ} {m q : ℕ} (hm : 0 < m)
    (h : clears (output b) (tape (padded B q)) m) :
    exactWidth B (m+2*q) :=
  unpad (sound (tape_reads _) b hm h)

theorem freeze (a : Tape) (B : Set ℕ) {m : ℕ} (hm : 0 < m)
    (h : clears (board a) (tape B) m) : scores (board (tape B)) (tape B) m :=
  (agnostic (tape_reads _) hm).mp ⟨readBit a,h⟩

theorem no_cheating {a : Tape} {B : Set ℕ} (ha : reads a B) :
    (∃ b, majorityAt (output b) a) ↔ majorityAt (board a) a := by
  refine ⟨?_,fun h => ⟨readBit a,h⟩⟩
  rintro ⟨b,m,hm,h⟩
  exact ⟨m,hm,(agnostic ha hm).mp ⟨b,move_free hm h⟩⟩

theorem exact_operating_point {a : Tape} {B : Set ℕ} (ha : reads a B)
    {m : ℕ} (hm : 0 < m) :
    (often fun n => ∀ s ∈ board a n, (m+1)*s.length ≤ 2*m*count a s) ↔
      ∀ z : ℤ, ∃ d ∈ D_A B, z ≤ d ∧ d < z+(m : ℤ) := by
  simpa only [scores,wins,atLevel,price,max_eq_right (show 1 ≤ m from hm),exactWidth] using (sharp ha hm).1

theorem ordinary_growth (b : Tape) (K : ℕ) :
    ∃ N, ∀ n ≥ N, K < (output b n).length ∧
        ∀ s ∈ output b n, K < s.length ∧ ∀ x ∈ s, K < x := by
  obtain ⟨N,hN⟩ := escape b K
  refine ⟨N,?_⟩
  intro n hn
  obtain ⟨hs,he,hk⟩ := form b n
  have hh := hN n hn
  refine ⟨by omega,?_⟩
  intro s hw
  have := hk _ hw
  exact ⟨by omega,fun x hx => lt_of_lt_of_le hh (hs.1 _ (List.mem_flatten.mpr ⟨_,hw,hx⟩))⟩

end Erdos332.Quota.Law

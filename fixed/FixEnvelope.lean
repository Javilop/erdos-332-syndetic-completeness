import FixSimultaneous

/-! A single envelope of positive count tests. The columns are finite.
They can be enumerated uniformly. No decision of nontermination is
required to receive a successful placement. -/
namespace Erdos332.Quota.Law.Fixed
open Nat.Partrec (Code)
open Nat.Partrec.Code
open Denumerable
set_option autoImplicit false

def tickets (t : ℕ) := 2^t

def issued (t c : ℕ) : Prop :=
  c = 0 ∨ (∃ e ≤ t, ∃ s, ping e s = true ∧ c ≤ s) ∨
    ∃ e ≤ t, ∃ j ≤ tickets t, ∃ y ∈ eval (ofNat Code e) (Nat.pair t j), c ≤ y

def hit (a : Tape) (m t : ℕ) :=
  ∃ c, issued t c ∧ wins a m (bank (t+1) c)

def upper (a : Tape) (m : ℕ) := often (hit a m)
def lower (a : Tape) (m : ℕ) := ∃ k, ∀ t ≥ k, hit a m t

theorem finite_column (t : ℕ) : ∃ U, ∀ c, issued t c → c ≤ U := by
  classical
  let first (e : ℕ) := if h : ∃ s, ping e s = true then Nat.find h else 0
  let out (p : ℕ × ℕ) := eval (ofNat Code p.1) (Nat.pair t p.2)
  let amount (p : ℕ × ℕ) := if h : (out p).Dom then (out p).get h else 0
  obtain ⟨A,hA⟩ := ((Set.finite_Iic t).image first).bddAbove
  obtain ⟨B,hB⟩ := (((Set.finite_Iic t).prod (Set.finite_Iic (tickets t))).image amount).bddAbove
  refine ⟨A+B,?_⟩
  rintro c (rfl|⟨e,he,s,hs,hc⟩|⟨e,he,j,hj,y,hy,hc⟩)
  · omega
  · have hu : first e = s := by
      unfold first
      have hh : ∃ k, ping e k = true := ⟨s,hs⟩
      rw [dite_eq_left hh]
      exact ping_unique (Nat.find_spec hh) hs
    have : s ≤ A := hA ⟨_,he,hu⟩
    omega
  have hv : amount (e,j) = y := by
    have hh : y ∈ out (e,j) := hy
    unfold amount
    rw [dite_eq_left hh.choose]
    exact Part.mem_unique (Part.get_mem _) hh
  have : y ≤ B := hB ⟨(e,j),⟨he,hj⟩,hv⟩
  omega

theorem recorded (n : ℕ) : issued (rank n - 1) (value n) := by
  by_cases hh : fired n = true
  · obtain ⟨he,hp,hc⟩ := slot hh
    simp only [rank,value,ite_eq_left hh]
    exact Or.inr (Or.inl ⟨_,by omega,_,hp,hc⟩)
  exact Or.inl (by simp [value,hh])

variable {A : Set ℕ} {a : Tape} {m : ℕ}

theorem upper_from (h : scores row a m) : upper a m := by
  intro K
  obtain ⟨N,hN⟩ := later K
  obtain ⟨n,hn,hw⟩ := h N
  have hr := hN n hn
  refine ⟨rank n-1,by omega,value n,recorded n,?_⟩
  rwa [Nat.sub_add_cancel (positive_rank n)]

theorem upper_of_lower (h : lower a m) : upper a m := by
  obtain ⟨k,hk⟩ := h
  exact fun K => ⟨K+k,by omega,hk _ (by omega)⟩

theorem upper_bound (ha : reads a A) (hm : 0 < m) (h : upper a m) : exactWidth A m := by
  by_contra hn
  obtain ⟨C,hC⟩ := ceiling ha hm hn
  obtain ⟨t,ht,c,_,hw⟩ := h C
  obtain ⟨s,hs,hi⟩ := hC (t+1) (by omega) c
  have hl := (bank_shape (t+1) c).2.2 s hs
  have hb := level_strict hm (by omega) (hw s hs)
  exact hi 0 hb

theorem lower_bound (ha : reads a A) (hm : 0 < m) (h : lower a m) : exactWidth A m :=
  upper_bound ha hm (upper_of_lower h)

theorem upper_maximal (ha : A ∈ maximal) (hm : 0 < m) :
    upper (tape A) m ↔ exactWidth A m :=
  ⟨upper_bound (tape_reads _) hm,fun h => upper_from ((positive_exact ha hm).1.mpr h)⟩

end Erdos332.Quota.Law.Fixed

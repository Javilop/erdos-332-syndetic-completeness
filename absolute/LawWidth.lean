import LawClock

/-! Any stream of responses to the switch gives a sound certificate on
any tape. The responses of the tape itself make all these bounds exact. -/
namespace Erdos332.Quota.Law
set_option autoImplicit false

def often (P : ℕ → Prop) : Prop := ∀ K, ∃ n ≥ K, P n

def scores (R : ℕ → Panel) (a : Tape) (m : ℕ) :=
  often fun n => wins a m (R n)

def clears (R : ℕ → Panel) (a : Tape) (m : ℕ) :=
  often fun n => strong a m (R n)

variable {a : Tape} {B : Set ℕ} {m : ℕ}

theorem can_win (ha : reads a B) (h : target B m) : scores (board a) a m := by
  intro K
  have hh : ∃ n, readBit a n = true ∧ level n = m ∧ K < size n := by
    obtain ⟨c,hc⟩ := available ha h (K+m+1)
    obtain ⟨n,hl,hs,hr⟩ := scheduled (show m < K+m+1 by omega) c
    refine ⟨n,?_,hl,by omega⟩
    unfold readBit offer
    rw [hl,hs,hr]
    exact (test_iff _ _ _).mpr hc
  obtain ⟨n,hn,hg,hl⟩ := hits_record (readBit a) m K hh
  refine ⟨n,hn,?_⟩
  have hh := ((gate _ _).mp hg).1
  unfold readBit at hh
  rw [hl] at hh
  change wins a m (board a n)
  unfold board output
  rw [ite_eq_left hg]
  exact (test_iff _ _ _).mp hh

theorem level_strict {s : Cell} (hm : 0 < m) (hs : 0 < s.length) (h : atLevel a m s) :
    beats a (m+1) s := by
  unfold atLevel price at h
  unfold beats price
  rw [max_eq_right hm] at h
  rw [max_eq_right (by omega : 1 ≤ m+1)]
  have he : s.length < 2*count a s := by
    by_contra hn
    have hu := Nat.mul_le_mul_left m (le_of_not_gt hn)
    nlinarith only [hu,h,hs]
  nlinarith only [he,h]

theorem move_free {b : Tape} (hm : 0 < m) (h : scores (output b) a m) :
    clears (output b) a m := by
  intro K
  obtain ⟨n,hn,hw⟩ := h K
  refine ⟨n,hn,fun s hs => ⟨0,?_⟩⟩
  have h1 := (depth_bounds b n).1
  have h2 := (form b n).2.2 s hs
  exact level_strict hm (by omega) (hw s hs)

theorem sound (ha : reads a B) (b : Tape) (hm : 0 < m)
    (h : clears (output b) a m) : exactWidth B m := by
  by_contra hn
  obtain ⟨C,hC⟩ := ceiling ha hm hn
  obtain ⟨N,hN⟩ := escape b C
  obtain ⟨n,hn,hw⟩ := h N
  obtain ⟨c,hc⟩ := output_code b n
  obtain ⟨s,hs,hi⟩ := hC _ (hN n hn).le c
  rw [hc] at hw
  obtain ⟨v,hv⟩ := hw _ hs
  exact hi v hv

theorem sharp (ha : reads a B) (hm : 0 < m) :
    (scores (board a) a m ↔ exactWidth B m) ∧ (clears (board a) a m ↔ exactWidth B m) := by
  have h1 : exactWidth B m → scores (board a) a m :=
    fun hw => can_win ha (exact_target hw)
  have h2 : scores (board a) a m → clears (board a) a m :=
    fun hs => move_free hm hs
  have h3 : clears (board a) a m → exactWidth B m := sound ha _ hm
  exact ⟨⟨fun h => h3 (h2 h),h1⟩,⟨h3,fun h => h2 (h1 h)⟩⟩

theorem finite_zero (ha : reads a B) (hf : B.Finite) (b : Tape) :
    ∃ N, ∀ n ≥ N, ∀ s ∈ output b n, ∀ v, count (shift a v) s = 0 := by
  obtain ⟨C,hC⟩ := hf.bddAbove
  obtain ⟨N,hN⟩ := escape b C
  refine ⟨N,?_⟩
  intro n hn s hs v
  have he : ∀ i ∈ s, shift a v i = (fun _ => false) i := by
    intro i hi
    have hu := (form b n).1.1 i (List.mem_flatten.mpr ⟨s,hs,hi⟩)
    have hh := hN n hn
    have hne : a (i+v) ≠ true := fun h =>
      (not_lt_of_ge (hC ((ha _).mp h))) (by omega)
    simp [shift,hne]
  rw [count_same s he]
  clear he hs
  induction s with
  | nil => rfl
  | cons i l ih => simp [count,bit,ih]

theorem baseline (ha : reads a B) : scores (board a) a 0 ↔ B.Infinite := by
  refine ⟨?_,fun hi => can_win ha ⟨hi,fun hh => (Nat.lt_irrefl _ hh).elim⟩⟩
  intro h hf
  obtain ⟨N,hN⟩ := finite_zero ha hf (readBit a)
  obtain ⟨n,hn,hw⟩ := h N
  obtain ⟨_,hl,hk⟩ := form (readBit a) n
  have hp := (depth_bounds (readBit a) n).1
  obtain ⟨s,hs⟩ := List.length_pos_iff_exists_mem.mp (by omega : 0 < (output (readBit a) n).length)
  have hx := hk _ hs
  have hz : count a s = 0 := hN n hn s hs 0
  have he := hw s hs
  unfold atLevel at he
  rw [hz,Nat.mul_zero,Nat.one_mul] at he
  omega

end Erdos332.Quota.Law

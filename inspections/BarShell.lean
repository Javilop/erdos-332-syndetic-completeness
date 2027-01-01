import BarFinite

namespace Erdos332.Quota.Law.Fixed.Inspection
set_option autoImplicit false

/-! The integer shell [v²,(v+1)²) provides one slot for each
requested value up to v. Consecutive shells order the placements. -/

def base (R i : ℕ) := (R+i)^2
def slot (R i d : ℕ) := Nat.pair d (R+i)

theorem base_mono (R : ℕ) : Monotone (base R) := by
  intro i j h
  unfold base
  exact Nat.pow_le_pow_left (by omega) _

theorem base_end (R : ℕ) : base R R = spanTime R := by
  rw [spanTime,two_mul,base]

theorem slot_band {R i d : ℕ} (hR : 0 < R) (hd : d ≤ i) :
    base R i ≤ slot R i d ∧ slot R i d < base R (i+1) := by
  unfold base slot
  rw [Nat.pair,ite_eq_left (by omega : d < R+i)]
  constructor <;> nlinarith

theorem slot_lt {R i d : ℕ} (hi : i < R) (hd : d ≤ i) :
    slot R i d < spanTime R := by
  rw [← base_end]
  exact lt_of_lt_of_le (slot_band (by omega : 0 < R) hd).2 (base_mono R hi)

theorem slot_order {R i j u v : ℕ} (hR : 0 < R) (hi : i < j)
    (hu : u ≤ i) (hv : v ≤ j) : slot R i u < slot R j v :=
  lt_of_lt_of_le (slot_band hR hu).2 ((base_mono R hi).trans (slot_band hR hv).1)

theorem shell_row {R r : ℕ} (_h : r ≤ R) {v : ℕ → ℕ} (b : Tape)
    (lo : ∀ i < r, r ≤ v i)
    (hi : ∀ i < r, v i < spanTime R)
    (inc : ∀ i j, i < j → j < r → v i < v j) :
    rowOK (traceSet b) (horizon R) r (fun i => anchor (v i)) := by
  have he (i j : ℕ) (hij : v i < j) (hir : i < r) :
      anchor (v i) + (i+1) < anchor j := by
    have := lo i hir
    have := across (v i)
    have := anchors.monotone (show v i+1 ≤ j from hij)
    omega
  exact ⟨fun i hir => ⟨(lo i hir).trans (start_ge _),he _ _ (hi i hir) hir,
    ⟨_,Or.inl rfl⟩⟩,fun i j hij hj => he i _ (inc i j hij hj) (by omega)⟩

theorem finite_jump {b : Tape} {j N : ℕ} (h : j < height b N) :
    ∃ n < N, height b n = j ∧ b n = true := by
  induction N with
  | zero => exact False.elim (Nat.not_lt_zero _ h)
  | succ N ih =>
    by_cases hj : j < height b N
    · obtain ⟨i,hi,hu⟩ := ih hj
      exact ⟨i,by omega,hu⟩
    rw [tick] at h
    split at h
    · exact ⟨N,by omega,by omega,by assumption⟩
    omega

theorem early_full {b : Tape} {r R : ℕ} (hr : 0 < r) (h : r ≤ R)
    (he : spanTime r ≤ height b (spanTime R)) :
    stripe (traceSet b) (horizon R) r 1 := by
  have hx (i : ℕ) (hi : i < r) : ∃ n, n < spanTime R ∧
      height b n = slot r i i ∧ b n = true :=
    finite_jump (lt_of_lt_of_le (slot_lt hi le_rfl) he)
  choose! v hv using hx
  have lo (i : ℕ) (hi : i < r) : r ≤ v i := by
    have hh := hle b (v i)
    rw [(hv i hi).2.1,slot] at hh
    exact (Nat.le_add_right _ _).trans ((Nat.right_le_pair ..).trans hh)
  have inc (i j : ℕ) (hij : i < j) (hj : j < r) : v i < v j := by
    by_contra! hji
    have hh := hmono b hji
    rw [(hv j hj).2.1,(hv i (by omega)).2.1] at hh
    exact not_lt_of_ge hh (slot_order hr hij le_rfl le_rfl)
  refine ⟨_,shell_row h b lo (fun i hi => (hv i hi).1) inc,?_⟩
  intro z hz
  obtain ⟨_,h1,h2⟩ := hv z hz
  refine ⟨z,le_rfl,by omega,v z,Or.inr ?_⟩
  rw [reach,ite_eq_left h2,h1,gap,slot,(digits ..).1]

end Erdos332.Quota.Law.Fixed.Inspection

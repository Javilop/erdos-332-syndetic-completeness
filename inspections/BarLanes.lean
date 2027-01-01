import BarPositive

namespace Erdos332.Quota.Law.Fixed.Inspection
set_option autoImplicit false

/-! A concrete family with no supplied recurrence hypothesis.
A promotion realizes the next elementary request. A stalled count
enforces a lattice, with step depending on where the count stalls. -/

def height (b : Tape) : ℕ → ℕ :=
  Nat.rec 0 (fun n j => j + if b n then 1 else 0)

def unbounded (b : Tape) := ∀ j, ∃ n, j < height b n
def anchor (n : ℕ) := (n+2)^3
def space (j n : ℕ) := (j+2)*gap n
def reach (b : Tape) (n : ℕ) :=
  if b n then gap (height b n) else space (height b n) n

def traceSet (b : Tape) : Set ℕ :=
  {y | ∃ n, y = anchor n ∨ y = anchor n + reach b n}

def lanes (a : Tape) := ∃ b, traceSet b ⊆ points a

variable {b : Tape}

theorem tick (b : Tape) (n : ℕ) :
    height b (n+1) = height b n + if b n then 1 else 0 := rfl

theorem hmono (b : Tape) : Monotone (height b) :=
  monotone_nat_of_le_succ (fun i => (tick b i).symm ▸ Nat.le_add_right _ _)

theorem hle (b : Tape) (n : ℕ) : height b n ≤ n := by
  induction n with
  | zero => exact le_rfl
  | succ n ih => rw [tick];split <;> omega

theorem jumped (hu : unbounded b) (j : ℕ) : ∃ n, height b n = j ∧ b n = true := by
  have hk := Nat.find_spec (hu j)
  have hmin : ∀ i < Nat.find (hu j), ¬ j < height b i := fun _ h => Nat.find_min (hu j) h
  generalize Nat.find (hu j) = k at hk hmin
  cases k with
  | zero => exact False.elim (Nat.not_lt_zero _ hk)
  | succ n =>
    refine ⟨n,?_⟩
    have hh := hmin n (Nat.lt_succ_self _)
    rw [tick] at hk
    split at hk
    · exact ⟨by omega,by assumption⟩
    omega

theorem frozen_height (h : ¬unbounded b) :
    ∃ k j, ∀ n ≥ k, height b n = j ∧ b n = false := by
  unfold unbounded at h
  push Not at h
  obtain ⟨u,hu⟩ := h
  have hh : BddAbove (Set.range (height b)) :=
    ⟨u,by rintro _ ⟨i,rfl⟩;exact hu i⟩
  let L := Set.range (height b)
  obtain ⟨k,hk⟩ := Nat.sSup_mem (Set.range_nonempty (height b)) hh
  have he (n : ℕ) (hn : k ≤ n) : height b n = sSup L :=
    le_antisymm (le_csSup hh ⟨n,rfl⟩) (hk ▸ hmono b hn)
  refine ⟨k,sSup L,fun n hn => ⟨he n hn,?_⟩⟩
  have hx := he (n+1) (by omega)
  rw [tick,he n hn] at hx
  exact Bool.eq_false_iff.mpr fun h => by rw [h] at hx;simp at hx

theorem start_ge (i : ℕ) : i ≤ anchor i := by
  unfold anchor
  nlinarith [Nat.zero_le (i^2),Nat.zero_le (i^3)]

theorem full_trace (hu : unbounded b) : D_A (traceSet b) = Set.univ := by
  have hpos (d : ℕ) (hd : 0 < d) : (d : ℤ) ∈ D_A (traceSet b) := by
    apply (mem_iff _ _).mpr
    intro N
    let j := Nat.pair (d-1) N
    obtain ⟨n,hn,hb⟩ := jumped hu j
    have hN := Nat.right_le_pair (d-1) N
    have h1 := hle b n
    have h2 := start_ge n
    have he : reach b n = d := by
      rw [reach,ite_eq_left hb,hn,gap,(digits ..).1];omega
    refine ⟨anchor n+reach b n,anchor n,⟨n,Or.inr rfl⟩,⟨n,Or.inl rfl⟩,?_,?_,by omega⟩ <;>
      unfold j at hn <;> omega
  apply Set.eq_univ_of_forall
  intro z
  rcases lt_trichotomy z 0 with hz|hz|hz
  · have hh := symmetry _ (hpos (-z).toNat (by omega))
    rwa [show -(((-z).toNat : ℤ)) = z by omega] at hh
  · rw [hz]; exact width_zero (hpos 1 (by decide))
  have hh := hpos z.toNat (by omega)
  rwa [show (z.toNat : ℤ) = z by omega] at hh

theorem lattice {u : ℕ} (hu : 0 < u) (A : Set ℕ)
    (h : ∀ i, ∃ n, i ≤ n ∧ ∀ d ≥ n, anchor d ∈ A ∧ anchor d + u*gap d ∈ A) :
    exactWidth A u := by
  apply (unsigned hu).mpr
  intro z hz
  let p := (z-1)/u
  let w := u*(p+1)
  have he : z ≤ w ∧ w < z+u := by
    have := Nat.div_add_mod (z-1) u
    have := Nat.mod_lt (z-1) hu
    unfold w p
    rw [Nat.mul_add,Nat.mul_one];omega
  refine ⟨w,(mem_iff ..).mpr ?_,he⟩
  intro N
  obtain ⟨n,hn,hx⟩ := h N
  let d := Nat.pair p n
  have hd : n ≤ d := Nat.right_le_pair _ _
  have hi := hx d hd
  have hw : u*gap d = w := by rw [gap,(digits ..).1]
  have hs := start_ge d
  exact ⟨_,_,hi.2,hi.1,by omega,by omega,by omega⟩

theorem always_safe (b : Tape) : HasBoundedGaps (D_A (traceSet b)) := by
  by_cases hu : unbounded b
  · rw [full_trace hu]
    exact ⟨1,by decide,fun z => ⟨z,Set.mem_univ _,le_rfl,by omega⟩⟩
  obtain ⟨k,j,hj⟩ := frozen_height hu
  refine ⟨j+2,by omega,lattice (by omega : 0 < j+2) _ ?_⟩
  intro i
  refine ⟨k+i,by omega,fun d hd => ⟨⟨d,Or.inl rfl⟩,⟨d,Or.inr ?_⟩⟩⟩
  obtain ⟨he,hb⟩ := hj d (by omega)
  rw [reach,hb,he]; rfl

theorem lanes_safe {a : Tape} (ha : lanes a) : HasBoundedGaps (D_A (points a)) := by
  obtain ⟨b,hb⟩ := ha
  obtain ⟨m,hm,hw⟩ := always_safe b
  exact ⟨m,hm,wider hb hw⟩

end Erdos332.Quota.Law.Fixed.Inspection

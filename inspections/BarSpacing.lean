import BarSwitch

namespace Erdos332.Quota.Law.Fixed.Inspection
set_option autoImplicit false

/-! The two sites in slot i lie strictly before slot i+1. The
intervening gap tends to infinity, uniformly over all tapes. -/

def imageOf (r : Pattern) (b : Tape) :=
  {y | ∃ n, y = anchor n ∨ y = anchor n + r b n}

def small (r : Pattern) := ∀ b n, r b n ≤ (n+2)^2

theorem reach_small : small reach := by
  intro b n
  have hh := hle b n
  have h1 := left_small n
  have h2 := left_small (height b n)
  unfold reach space gap
  split
  · nlinarith
  rw [sq]
  exact Nat.mul_le_mul (by omega) (by omega)

theorem across (n : ℕ) : anchor n + (n+2)^2 + n+1 < anchor (n+1) := by
  unfold anchor
  nlinarith [Nat.zero_le (n^2)]

theorem anchors : StrictMono anchor :=
  strictMono_nat_of_lt_succ fun i => by have := across i;omega

variable {r : Pattern} {b : Tape}

theorem distinct_slots (hs : small r) {i j : ℕ} (h : i < j) :
    anchor i + r b i + i+1 < anchor j := by
  have := hs b i
  have := across i
  have := anchors.monotone (show i+1 ≤ j from h)
  omega

theorem locked_gap (hs : small r) {m k : ℕ} (hm : 0 < m)
    (ht : ∀ i ≥ k, m < r b i) : ¬exactWidth (imageOf r b) m := by
  intro hw
  obtain ⟨d,hd,hl,hr⟩ := (unsigned hm).mp hw 1 (by decide)
  obtain ⟨x,y,⟨i,hi⟩,⟨j,hj⟩,hx,hy,hxy⟩ := (mem_iff ..).mp hd (anchor (k+m))
  have hi' : k+m ≤ i := by
    by_contra! h
    have := distinct_slots (b := b) hs h
    omega
  have hj' : k+m ≤ j := by
    by_contra! h
    have := distinct_slots (b := b) hs h
    omega
  rcases lt_trichotomy i j with h|h|h
  · have := distinct_slots (b := b) hs h
    omega
  · subst j
    have := ht i (by omega)
    omega
  have := distinct_slots (b := b) hs h
  omega

theorem tape_cont (hc : causal r) : Continuous (fun b => tape (imageOf r b)) := by
  apply continuous_pi
  intro x
  have hh (a d : Tape) (he : ∀ i < x+1, a i = d i)
      (hx : x ∈ imageOf r a) : x ∈ imageOf r d := by
    obtain ⟨i,hi⟩ := hx
    have := start_ge i
    exact ⟨i,by rw [← hc a d i (fun j hj => he j (by omega))];exact hi⟩
  constructor
  intro s _
  apply open_local (P := fun a => tape (imageOf r a) x ∈ s) (x+1)
  intro a d he
  have hu : tape (imageOf r a) x = tape (imageOf r d) x :=
    Bool.eq_iff_iff.mpr ((tape_reads _ _).trans (Iff.trans
      ⟨hh a d he,hh d a (fun i hi => (he i hi).symm)⟩ (tape_reads _ _).symm))
  rw [hu]
  exact id

end Erdos332.Quota.Law.Fixed.Inspection

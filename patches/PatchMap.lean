import PatchSignals
import PatchLevel

namespace Erdos332.Patch
open Set
open scoped Classical
noncomputable section
set_option autoImplicit false

def readout (I : Set ℕ) (u : ℕ → ℕ) (X Y : Tape → MatrixBits) (x : Tape) : Tape :=
  fun a => decide (a ∈ code I u (X x) (Y x))

theorem ones_readout (I : Set ℕ) (u : ℕ → ℕ) (X Y : Tape → MatrixBits) (x : Tape) :
    ones (readout I u X Y x) = code I u (X x) (Y x) := by
  ext a
  simp [ones,readout]

def sameBits (a : ℕ) (X Y : MatrixBits) : Prop :=
  ∀ i ≤ a, ∀ n ≤ a, X (i,n) = Y (i,n)

theorem localBits {X : Tape → MatrixBits} (h : Continuous X) (x : Tape) (a : ℕ) :
    ∃ b, ∀ y, agree b x y → sameBits a (X x) (X y) := by
  let S := (Set.Iic a) ×ˢ (Set.Iic a)
  have hs : S.Finite := (finite_Iic _).prod (finite_Iic _)
  have hb : ∀ t : ℕ × ℕ, ∃ b, ∀ y, agree b x y → X x t = X y t := by
    intro t
    have hc : Continuous (fun z => X z t) := (continuous_apply t).comp h
    have ho := (isOpen_discrete ({X x t} : Set Bool)).preimage hc
    obtain ⟨b,hb⟩ := has_prefix ho (x := x) (show X x t ∈ ({X x t} : Set Bool) from rfl)
    exact ⟨b,fun y hy => (show X y t = X x t from hb y hy).symm⟩
  choose len hlen using hb
  obtain ⟨b,hm⟩ := (hs.image len).exists_le
  refine ⟨b,fun y hy i hi n hn => hlen (i,n) y ?_⟩
  have hh : (i,n) ∈ S := ⟨hi,hn⟩
  exact fun l hl => hy l (hl.trans_le (hm _ (mem_image_of_mem len hh)))

theorem sameReset {a i n : ℕ} {Y Z : MatrixBits} (hy : sameBits a Y Z)
    (hi : i ≤ a) (hn : n ≤ a) : reset Y i n = reset Z i n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [reset, reset, hy _ hi n (by omega), ih (by omega)]

theorem transport {I : Set ℕ} {u : ℕ → ℕ} {a : ℕ} {X Y X' Y' : MatrixBits}
    (hx : sameBits a X X') (hy : sameBits a Y Y') (ha : a ∈ code I u X Y) :
    a ∈ code I u X' Y' := by
  obtain ⟨d,hf,hs⟩ := ha
  have hd : d ≤ a := (Nat.lt_pow_self (by decide : 1 < 3)).le.trans (extent hs).1
  have hi : (Nat.unpair d).1 ≤ a := le_trans
    (by simpa only [Nat.pair_unpair] using Nat.left_le_pair (Nat.unpair d).1 (Nat.unpair d).2) hd
  have hn : (Nat.unpair d).2 ≤ a := le_trans
    (by simpa only [Nat.pair_unpair] using Nat.right_le_pair (Nat.unpair d).1 (Nat.unpair d).2) hd
  refine ⟨d,⟨hf.1,(hx _ hi _ hn).symm.trans hf.2⟩,?_⟩
  unfold floorD at hs ⊢
  rwa [sameReset hy hi hd] at hs

theorem read_continuous (I : Set ℕ) (u : ℕ → ℕ) {X Y : Tape → MatrixBits}
    (hx : Continuous X) (hy : Continuous Y) : Continuous (readout I u X Y) := by
  apply continuous_pi
  intro a
  rw [continuous_discrete_rng]
  intro v
  rw [isOpen_iff_forall_mem_open]
  intro x hv
  obtain ⟨b,hb⟩ := localBits hx x a
  obtain ⟨c,hc⟩ := localBits hy x a
  refine ⟨_,?_,cylinder_open (max b c) x,fun _ _ => rfl⟩
  intro y h
  have e := hb y (fun i hi => h i (by omega))
  have g := hc y (fun i hi => h i (by omega))
  have eq : a ∈ code I u (X x) (Y x) ↔ a ∈ code I u (X y) (Y y) :=
    ⟨transport e g,transport (fun i hi j hj => (e i hi j hj).symm)
      (fun i hi j hj => (g i hi j hj).symm)⟩
  change decide (a ∈ code I u (X y) (Y y)) = v
  simpa only [← propext eq] using (show decide (a ∈ code I u (X x) (Y x)) = v from hv)

end
end Erdos332.Patch

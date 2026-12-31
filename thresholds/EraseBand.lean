import QuotaSlots

/-! Thick distance bands and shifted cells. Only the left strip is charged. -/
namespace Erdos332.Quota.Erase
open Finset
open scoped Classical
set_option autoImplicit false

structure Band where
  W : ℕ
  P : ℕ
  q : ℕ
  hw : 0 < W
  hp : 0 < P
  hq : 2 ≤ q

namespace Band
variable (b : Band)

def L := b.P * b.W
def D := b.q * b.L
def H := b.D + b.L
def broad (T : Set ℕ) := ∀ d : ℕ, b.D ≤ d + b.L → d ≤ b.H → d ∈ T
def near (d : ℕ) := b.D ≤ d + b.W ∧ d ≤ b.D + b.W
def shifted (t x : ℕ) := x + t * b.W
def cell (t x : ℕ) := b.shifted t x / b.L
def cut (t x : ℕ) := b.shifted t x < b.cell t x * b.L + b.W

theorem lp : 0 < b.L := Nat.mul_pos b.hp b.hw
theorem wl : b.W ≤ b.L := Nat.le_mul_of_pos_left b.W b.hp
theorem dl : 2 * b.L ≤ b.D := Nat.mul_le_mul_right _ b.hq
theorem wh : b.W ≤ b.H := by unfold H; have := b.wl; omega

theorem make {T : Set ℕ} (ht : thick T) {w p : ℕ} (hw : 0 < w) (hp : 0 < p) :
    ∃ b : Band, b.W = w ∧ b.P = p ∧ b.broad T := by
  let l := p*w
  have hl : 0 < l := Nat.mul_pos hp hw
  obtain ⟨z,_,hz⟩ := ht (4*l) (by omega)
  refine ⟨⟨w,p,z/l+2,hw,hp,Nat.le_add_left _ _⟩,rfl,rfl,?_⟩
  intro d h1 h2
  change (z/l+2)*l ≤ d+l at h1
  change d ≤ (z/l+2)*l + l at h2
  have hd := Nat.mul_div_le z l
  have hu := Nat.lt_mul_div_succ z hl
  rw [Nat.mul_add,Nat.mul_one,Nat.mul_comm l (z/l)] at hu
  rw [Nat.mul_comm l (z/l)] at hd
  rw [Nat.add_mul] at h1 h2
  exact hz _ (by omega) (by omega)

theorem low (t x : ℕ) : b.cell t x * b.L ≤ b.shifted t x := by
  rw [Nat.mul_comm]
  exact Nat.mul_div_le _ _

theorem high (t x : ℕ) : b.shifted t x < b.cell t x * b.L + b.L := by
  have hu := Nat.lt_mul_div_succ (b.shifted t x) b.lp
  rw [Nat.mul_add,Nat.mul_one,Nat.mul_comm b.L (_ / _)] at hu
  exact hu

theorem kept {t x : ℕ} (h : ¬b.cut t x) :
    b.cell t x * b.L + b.W ≤ b.shifted t x := le_of_not_gt h

theorem scale {i j : ℕ} (h : i < j) : i * b.L + b.L ≤ j * b.L := by
  simpa only [Nat.succ_mul] using Nat.mul_le_mul_right b.L (show i + 1 ≤ j from h)

theorem one_cut {t u x : ℕ} (ht : t < u) (hu : u < b.P)
    (hx : b.cut t x) (hy : b.cut u x) : False := by
  have h1 := Nat.mul_le_mul_right b.W (show t+1 ≤ u from ht)
  have h2 := Nat.mul_le_mul_right b.W (show u+1 ≤ b.P from hu)
  rw [Nat.succ_mul] at h1 h2
  change u * b.W + b.W ≤ b.L at h2
  have h3 := b.low t x
  have h4 := b.low u x
  unfold cut at hx hy
  unfold shifted at hx hy h3 h4
  by_cases he : b.cell t x < b.cell u x
  · have := b.scale he
    omega
  have := Nat.mul_le_mul_right b.L (le_of_not_gt he)
  omega

theorem close_cell {t x y : ℕ} (hx : ¬b.cut t x) (hy : ¬b.cut t y)
    (hxy : x < y) (hd : y-x ≤ b.W) : b.cell t y = b.cell t x := by
  have x1 := b.kept hx
  have x2 := b.high t x
  have y1 := b.kept hy
  have y2 := b.high t y
  unfold shifted at x1 x2 y1 y2
  rcases lt_trichotomy (b.cell t y) (b.cell t x) with h|h|h
  · have := b.scale h
    omega
  · exact h
  have := b.scale h
  omega

theorem near_cell {t x y : ℕ} (hx : ¬b.cut t x) (hy : ¬b.cut t y)
    (hxy : x < y) (hd : b.near (y-x)) : b.cell t y = b.cell t x + b.q := by
  have x1 := b.kept hx
  have x2 := b.high t x
  have y1 := b.kept hy
  have y2 := b.high t y
  unfold shifted at x1 x2 y1 y2
  unfold near D at hd
  rcases lt_trichotomy (b.cell t y) (b.cell t x + b.q) with h|h|h
  · have hs := b.scale h
    rw [Nat.add_mul] at hs
    omega
  · exact h
  have hs := b.scale h
  rw [Nat.add_mul] at hs
  omega

theorem cross {t x y : ℕ} {T : Set ℕ} (hb : b.broad T)
    (he : b.cell t y = b.cell t x + b.q) :
    x < y ∧ y-x ≤ b.H ∧ y-x ∈ T := by
  have x1 := b.low t x
  have x2 := b.high t x
  have y1 := b.low t y
  have y2 := b.high t y
  rw [he,Nat.add_mul] at y1 y2
  unfold shifted at x1 x2 y1 y2
  have h := b.dl
  have := b.lp
  unfold D at h
  have hh : y-x ≤ b.H := by unfold H D; omega
  exact ⟨by omega,hh,hb _ (by unfold D; omega) hh⟩

end Band

end Erdos332.Quota.Erase

import RadScale

/-! Finite unions with one mixed radix and independently varying digit alphabets. -/
namespace Erdos332.DigitUnion
open Erdos332.Radix
open Erdos332.Orbit hiding circle
set_option autoImplicit false


structure Family (ι : Type) where
  base : ℕ → ℕ
  digit : ι → ℕ → Set ℕ
  two : ∀ i, 2 ≤ base i
  valid : ∀ t i, Tile (base i) (digit t i)

namespace Family
variable {ι : Type} (f : Family ι) {i j : ι} {r n h m : ℕ}

def part (i : ι) : System where
  base := f.base
  digit := f.digit i
  two := f.two
  valid := f.valid i

def numbers := {x : ℕ | ∃ i, x ∈ (f.part i).cantor}
def P : ℕ → ℕ
  | 0 => 1
  | t+1 => P t * f.base t

def thin (i : ι) := Often (fun t => f.base t - 1 ∉ f.digit i t)
def common (i j : ι) (t : ℕ) :=
  ∃ e, 0 < e ∧ e ∈ f.digit i t ∧ e ∈ f.digit j t
def live (i j : ι) := Often (f.common i j)

def coversAt (i j : ι) (t : ℕ) :=
  ∀ d : ℤ, ∃ a ∈ f.digit i t, ∃ b ∈ f.digit j t, ∃ c : ℤ,
    d = (a : ℤ) - b + f.base t * c

def passes := ∃ i j, f.live i j ∧ Beyond (f.coversAt i j)

theorem sizes (i : ι) (n : ℕ) : (f.part i).size n = f.P n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [System.size,P,ih];rfl

theorem growth (n : ℕ) : n < f.P n := by
  induction n with
  | zero => simp [P]
  | succ n ih =>
    rw [P]
    have := Nat.mul_le_mul_left (f.P n) (f.two n)
    omega

theorem pos (n : ℕ) : 0 < f.P n := lt_of_le_of_lt (Nat.zero_le _) (f.growth n)

theorem divides (h : r ≤ n) : f.P r ∣ f.P n := by
  induction h with
  | refl => exact dvd_refl _
  | step _ ih => rw [P];exact dvd_mul_of_dvd_left ih _

theorem tile (i : ι) (n : ℕ) : Tile (f.P n) ((f.part i).tile n) := by
  rw [←f.sizes i]
  exact (f.part i).valid_tile n

theorem split (i : ι) (n : ℕ) :
    (f.part i).cantor = join (f.P n) ((f.part i).tile n) ((f.part i).tail n) := by
  rw [←f.sizes i,(f.part i).tile_factor n]

theorem grow_tile (i : ι) (n : ℕ) :
    (f.part i).tile (n+1) = join (f.P n) ((f.part i).tile n) (f.digit i n) := by
  rw [System.tile,f.sizes]; rfl

theorem split_at (i : ι) (n : ℕ) {x : ℕ} (hx : x ∈ (f.part i).cantor) :
    ∃ a ∈ (f.part i).tile n, ∃ t, x = f.P n * t + a := by
  rw [f.split i n] at hx
  obtain ⟨t,_,a,ha,he⟩ := hx
  exact ⟨a,ha,t,he⟩

end Family

end Erdos332.DigitUnion

import RadDigits
import RadTiles

/-! Unrestricted mixed radices and the integer Cantor set of finite expansions. -/
namespace Erdos332.Radix
open Erdos332.Orbit
set_option autoImplicit false

structure System where
  base : ℕ → ℕ
  digit : ℕ → Set ℕ
  two : ∀ i, 2 ≤ base i
  valid : ∀ i, Tile (base i) (digit i)

namespace System
variable (s : System)

def size : ℕ → ℕ
  | 0 => 1
  | n+1 => size n * s.base n

def tile : ℕ → Set ℕ
  | 0 => {0}
  | n+1 => join (s.size n) (tile n) (s.digit n)

def finiteWord : ℕ → ℕ → Set ℕ
  | _, 0 => {0}
  | i, n+1 => join (s.base i) (s.digit i) (finiteWord (i+1) n)

def tail (i : ℕ) : Set ℕ := {x | ∃ n, x ∈ s.finiteWord i n}
def cantor : Set ℕ := s.tail 0

def C (n : ℕ) := cyclic (s.base n) (s.digit n)
def U (n : ℕ) := paired (s.base n) (s.digit n)
def J (n : ℕ) := touch (s.digit n)

def F (n m : ℕ) := lap (s.size n) (s.tile n) m
def G (n m : ℕ) := lap (s.size n+s.size n) (s.tile n) m

theorem size_gt (n : ℕ) : n < s.size n := by
  induction n with
  | zero => simp [size]
  | succ n ih =>
    have hh := Nat.mul_le_mul_left (s.size n) (s.two n)
    rw [size]
    omega

theorem valid_tile (n : ℕ) : Tile (s.size n) (s.tile n) := by
  induction n with
  | zero => exact ⟨rfl,by simp [tile,size]⟩
  | succ n ih => exact ih.joined (s.valid n)

theorem tail_zero (n : ℕ) : 0 ∈ s.tail n := ⟨0,rfl⟩

theorem tail_join (i : ℕ) : s.tail i = join (s.base i) (s.digit i) (s.tail (i+1)) := by
  ext x
  constructor
  · rintro ⟨n,h⟩
    cases n with
    | zero =>
      have he : x=0 := h
      exact ⟨0,s.tail_zero _,0,(s.valid i).start,by simp [he]⟩
    | succ n =>
      obtain ⟨a,ha,c,hc,hx⟩ := h
      exact ⟨a,⟨n,ha⟩,c,hc,hx⟩
  rintro ⟨a,⟨n,ha⟩,c,hc,hx⟩
  exact ⟨n+1,a,ha,c,hc,hx⟩

theorem digit_mem {i x : ℕ} (h : x ∈ s.digit i) : x ∈ s.tail i := by
  rw [s.tail_join i]
  exact ⟨0,s.tail_zero _,x,h,by simp⟩

theorem touch_tail {i : ℕ} (h : s.J i) : touch (s.tail i) := by
  obtain ⟨j,hj,hk⟩ := h
  exact ⟨j,s.digit_mem hj,s.digit_mem hk⟩

theorem tile_factor (n : ℕ) : s.cantor = join (s.size n) (s.tile n) (s.tail n) := by
  induction n with
  | zero =>
    ext x
    rw [(s.valid_tile 0).split]
    simp [size,tile,cantor,Nat.mod_one]
  | succ n ih =>
    rw [ih,s.tail_join n,size,tile]
    ext x
    constructor
    · rintro ⟨_,⟨y,hy,z,hz,rfl⟩,a,ha,rfl⟩
      exact ⟨y,hy,_,⟨z,hz,a,ha,rfl⟩,by ring⟩
    rintro ⟨y,hy,_,⟨z,hz,a,ha,rfl⟩,rfl⟩
    exact ⟨_,⟨y,hy,z,hz,rfl⟩,a,ha,by ring⟩

theorem tile_in (n : ℕ) : s.tile n ⊆ s.cantor := by
  rw [s.tile_factor n]
  exact fun a h => ⟨0,s.tail_zero _,a,h,by simp⟩

theorem initial {n x : ℕ} (h : x < s.size n) : x ∈ s.cantor ↔ x ∈ s.tile n := by
  rw [s.tile_factor n,(s.valid_tile n).split,Nat.div_eq_of_lt h,Nat.mod_eq_of_lt h]
  exact and_iff_right (s.tail_zero n)

theorem union_tiles : s.cantor = {x | ∃ i, x ∈ s.tile i} := by
  ext x
  exact ⟨fun h => ⟨x,(s.initial (s.size_gt x)).mp h⟩,fun ⟨i,hi⟩ => s.tile_in i hi⟩

end System

end Erdos332.Radix

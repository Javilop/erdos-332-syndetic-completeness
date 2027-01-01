import OrbTail
namespace Erdos332.Orbit
open scoped Classical
set_option autoImplicit false

/-- The parameter h is the last index. Blocks have positive length h+1. -/
abbrev Word (h : ℕ) := Fin (h+1) → Bool
noncomputable def bit (A : Set ℕ) (n : ℕ) : Bool := decide (n ∈ A)
@[simp] theorem bit_true {A : Set ℕ} {n : ℕ} : bit A n = true ↔ n ∈ A := by simp [bit]

def readAt (a : Tape) (h n : ℕ) : Word h := fun j => a (n+j.val)
def edge {h : ℕ} (x y : Word h) :=
  ∀ i : ℕ, ∀ hi : i < h, x ⟨i+1,by omega⟩ = y ⟨i,by omega⟩

def legal (a u : Tape) (h : ℕ) := ∀ j, ∃ n, readAt u h j = readAt a h n
def front {h : ℕ} {a : Tape} (v : Core (readAt a h)) := v.val 0

theorem word_path (a : Tape) (h i : ℕ) :
    edge (readAt a h i) (readAt a h (i+1)) := by
  intro j hj
  change a (i+(j+1)) = a (i+1+j)
  congr 1
  omega

variable {a : Tape} {h : ℕ} {z : ℕ → Core (readAt a h)}

theorem unpack (hz : ∀ i, inside (readAt a h) edge (z i) (z (i+1))) (j : ℕ) :
    readAt (front ∘ z) h j = (z j).val := by
  have step (i : ℕ) (hi : i < h+1) (k : ℕ) :
      front (z (k+i)) = (z k).val ⟨i,hi⟩ := by
    induction i generalizing k with
    | zero => rfl
    | succ i ih =>
      rw [show k+(i+1)=k+1+i by omega,ih (by omega)]
      exact (hz k i (by omega)).symm
  exact funext fun i => step i.val i.isLt j

theorem exact_dictionary {r : ℕ} (hz : universal (inside (readAt a h) edge) r z)
    (w : Word h) : (∃ i, readAt (front ∘ z) h i = w) ↔ recurrent (readAt a h) w := by
  constructor
  · rintro ⟨i,rfl⟩
    rw [unpack hz.2.1]
    exact (z i).property
  intro hw
  obtain ⟨i,e,_⟩ := hz.2.2.2 ⟨w,hw⟩
  exact ⟨i,(unpack hz.2.1 i).trans (congrArg Subtype.val e)⟩

theorem word_bound (a : Tape) (h : ℕ) :
    Fintype.card (Core (readAt a h)) ≤ 2^(h+1) := by
  exact (Fintype.card_subtype_le (recurrent (readAt a h))).trans
    (by simp [Word])

end Erdos332.Orbit

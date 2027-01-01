import OrbScale

/-! Local arithmetic on the two circles. All interval endpoints are integers. -/
namespace Erdos332.Radix
set_option autoImplicit false

structure Tile (p : ℕ) (S : Set ℕ) : Prop where
  start : 0 ∈ S
  lt : ∀ {i}, i ∈ S → i < p

variable {p m q : ℕ} {S : Set ℕ} {X Y : Set ℤ}

theorem Tile.pos (h : Tile p S) : 0 < p := h.lt h.start

def mark (p : ℕ) (S : Set ℕ) (X : Set ℤ) (d : ℤ) :=
  ∃ a ∈ S, ∃ b ∈ S, ∃ x ∈ X, d = (a : ℤ) - b + (p : ℤ)*x

def spanOK (p : ℕ) (S : Set ℕ) (X : Set ℤ) (m : ℕ) :=
  ∀ j : ℤ, ∃ d : ℤ, mark p S X d ∧ j ≤ d ∧ d < j + (m : ℤ)

def lap (p : ℕ) (S : Set ℕ) (m : ℕ) := spanOK p S Set.univ m

def thick (X : Set ℤ) := ∀ i : ℤ, i ∈ X ∨ i+1 ∈ X

theorem mark.center (t : Tile p S) {x : ℤ} (hx : x ∈ X) :
    mark p S X ((p : ℤ)*x) :=
  ⟨0,t.start,0,t.start,x,hx,by simp⟩

theorem mark.zero (t : Tile p S) (x : ℤ) :
    mark p S Set.univ ((p : ℤ)*x) := mark.center t (Set.mem_univ _)

theorem spanOK.mono (h : spanOK p S X m) (hs : X ⊆ Y) : spanOK p S Y m := by
  intro j
  obtain ⟨d,⟨a,ha,b,hb,x,hx,he⟩,hl,hr⟩ := h j
  exact ⟨d,⟨a,ha,b,hb,x,hs hx,he⟩,hl,hr⟩

theorem spanOK.single (h : spanOK p S X m) : lap p S m :=
  h.mono (Set.subset_univ X)

theorem lap.first (hp : 0 < p)
    (h : ∀ j : ℤ, 0 ≤ j → j < (p : ℤ) →
      ∃ d : ℤ, mark p S Set.univ d ∧ j ≤ d ∧ d < j + (m : ℤ)) : lap p S m := by
  intro j
  have hp' : (0 : ℤ) < p := by omega
  obtain ⟨d,⟨a,ha,b,hb,x,_,he⟩,hl,hr⟩ :=
    h (j%p) (Int.emod_nonneg _ (by omega)) (Int.emod_lt_of_pos _ hp')
  have := Int.emod_add_mul_ediv j (p : ℤ)
  exact ⟨d+p*(j/p),⟨a,ha,b,hb,x+j/p,trivial,by rw [mul_add,←add_assoc,←he]⟩,
    by omega,by omega⟩

theorem lap.trivialBound (t : Tile p S) : lap p S p := by
  apply lap.first t.pos
  intro j hj hjp
  by_cases h : j=0
  · exact ⟨_,mark.zero t 0,by simp [h],by simp [h,t.pos]⟩
  exact ⟨_,mark.zero t 1,by simpa using hjp.le,by rw [mul_one];omega⟩

theorem Tile.pad (t : Tile p S) (hp : p ≤ q) : Tile q S :=
  ⟨t.start,fun h => (t.lt h).trans_le hp⟩

theorem mark.near (t : Tile p S) {d : ℤ} (h : mark p S X d) :
    ∃ a ∈ S, ∃ b ∈ S, ∃ x ∈ X, d = (a : ℤ) - b + (p : ℤ)*x ∧
        (p : ℤ)*(x-1) < d ∧ d < (p : ℤ)*(x+1) := by
  obtain ⟨a,ha,b,hb,x,hx,rfl⟩ := h
  have := t.lt ha
  have := t.lt hb
  exact ⟨a,ha,b,hb,x,hx,rfl,by rw [mul_sub,mul_one];omega,by rw [mul_add,mul_one];omega⟩

end Erdos332.Radix

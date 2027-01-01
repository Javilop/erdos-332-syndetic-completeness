import OrbLift
namespace Erdos332.Orbit
open scoped Classical
set_option autoImplicit false

/-- Unfolding one positively long row of a circulant Boolean matrix. -/
def circle {p : ℕ} (hp : 0 < p) (b : Fin p → Bool) : Tape :=
  fun i => b ⟨i%p,Nat.mod_lt _ hp⟩

theorem circle_loop {p : ℕ} (hp : 0 < p) (b : Fin p → Bool) :
    repeats (circle hp b) p := by
  intro i
  simp [circle]

/-- Row zero meets every row after broadening a mark left by m-1 places. -/
def overlap {p : ℕ} (hp : 0 < p) (b : Fin p → Bool) (m : ℕ) :=
  ∀ j : Fin p, ∃ i : Fin p, ∃ t : Fin m,
    b i = true ∧ circle hp b (i.val+j.val+t.val) = true

/-- Only h+1-bit factors in a prefix of length N+h are queried. -/
def prefixTest (a : Tape) (h m N : ℕ) :=
  ∃ p, ∃ hp : 0 < p, p ≤ limitPeriod (2^(h+1)) ∧ ∃ b : Fin p → Bool,
    overlap hp b m ∧
    ∀ j : Fin p, ∃ n : Fin N, readAt (circle hp b) h j.val = readAt a h n.val

def test (a : Tape) (h m : ℕ) := ∃ N, prefixTest a h m N

variable {p m h : ℕ} {a : Tape}

theorem circle_at (hp : 0 < p) (b : Fin p → Bool) (i : Fin p) :
    circle hp b i.val = b i := by
  simp [circle,Nat.mod_eq_of_lt i.isLt]

theorem overlap_iff (hp : 0 < p) (b : Fin p → Bool) :
    overlap hp b m ↔ covers (circle hp b) p m := by
  constructor
  · intro hx j hj
    obtain ⟨i,t,h1,h2⟩ := hx ⟨j,hj⟩
    exact ⟨j+t.val,by omega,by omega,i.val,i.isLt,(circle_at hp b i).trans h1,
      by rw [←add_assoc]; exact h2⟩
  intro hx j
  obtain ⟨d,h1,h2,i,hi,hb,hc⟩ := hx j.val j.isLt
  refine ⟨⟨i,hi⟩,⟨d-j.val,by omega⟩,(circle_at hp b ⟨i,hi⟩).symm.trans hb,?_⟩
  change circle hp b (i+j.val+(d-j.val)) = true
  rwa [show i+j.val+(d-j.val)=i+d by omega]

theorem test_iff : test a h m ↔ feasible a h m := by
  constructor
  · rintro ⟨N,p,hp,hq,b,hx,ht⟩
    have hu := circle_loop hp b
    refine ⟨p,hp,hq,circle hp b,hu,?_,(overlap_iff hp b).mp hx⟩
    intro i
    obtain ⟨n,hn⟩ := ht ⟨i%p,Nat.mod_lt _ hp⟩
    refine ⟨n.val,Eq.trans ?_ hn⟩
    funext j
    change circle hp b (i+j.val) = circle hp b (i%p+j.val)
    rw [hu.reduce (i%p+j.val),Nat.mod_add_mod,←hu.reduce]
  rintro ⟨p,hp,hq,u,hu,hl,hc⟩
  let b : Fin p → Bool := fun i => u i.val
  have he : circle hp b = u := funext fun i => (hu.reduce i).symm
  choose n hn using hl
  let f (i : Fin p) := n i.val + 1
  refine ⟨Finset.univ.sup f,p,hp,hq,b,(overlap_iff hp b).mpr (by rwa [he]),?_⟩
  intro i
  have hi := Finset.le_sup (f:=f) (Finset.mem_univ i)
  exact ⟨⟨n i.val,hi⟩,by rw [he]; exact hn _⟩

end Erdos332.Orbit

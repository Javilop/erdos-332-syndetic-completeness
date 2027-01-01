import RadFill

/-! Single-digit tests and the exact passage between successive finite tiles. -/
namespace Erdos332.Radix
open Erdos332.Orbit
set_option autoImplicit false

variable {p b m : ℕ} {S E : Set ℕ}

def join (p : ℕ) (S E : Set ℕ) : Set ℕ :=
  {y | ∃ e ∈ E, ∃ a ∈ S, y = p*e+a}

def residues (b : ℕ) (E : Set ℕ) : Set ℤ := {z | mark b E Set.univ z}

def cyclic (b : ℕ) (E : Set ℕ) := ∀ i : ℤ, i ∈ residues b E
def paired (b : ℕ) (E : Set ℕ) := thick (residues (b+b) E)
def touch (E : Set ℕ) := ∃ i ∈ E, i+1 ∈ E

theorem Tile.joined (t : Tile p S) (e : Tile b E) : Tile (p*b) (join p S E) := by
  refine ⟨⟨0,e.start,0,t.start,by simp⟩,?_⟩
  rintro _ ⟨i,hi,j,hj,rfl⟩
  have hh := Nat.mul_le_mul_left p (show i+1 ≤ b from e.lt hi)
  rw [Nat.mul_succ] at hh
  have := t.lt hj
  omega

theorem mark.expand {d : ℤ} :
    mark (p*b) (join p S E) Set.univ d ↔ mark p S (residues b E) d := by
  constructor
  · rintro ⟨_,⟨e,he,a,ha,rfl⟩,_,⟨f,hf,c,hc,rfl⟩,x,_,rfl⟩
    exact ⟨a,ha,c,hc,_,⟨e,he,f,hf,x,trivial,rfl⟩,by push_cast; ring⟩
  rintro ⟨a,ha,c,hc,_,⟨e,he,f,hf,x,_,rfl⟩,rfl⟩
  exact ⟨_,⟨e,he,a,ha,rfl⟩,_,⟨f,hf,c,hc,rfl⟩,x,trivial,by push_cast;ring⟩

theorem step_lap :
    lap (p*b) (join p S E) m ↔ spanOK p S (residues b E) m := by
  unfold lap spanOK
  simp only [mark.expand]

theorem step_pad :
    lap (p*b+p*b) (join p S E) m ↔ spanOK p S (residues (b+b) E) m := by
  rw [←Nat.mul_add,step_lap]

theorem Tile.missing (e : Tile b E) : (b : ℤ) ∉ residues (b+b) E := by
  rintro ⟨a,ha,c,hc,x,_,he⟩
  have := e.lt ha
  have := e.lt hc
  by_cases hx : x ≤ 0
  · have := mul_nonpos_of_nonneg_of_nonpos (show (0 : ℤ) ≤ ↑(b+b) by omega) hx
    omega
  have hh := mul_le_mul_of_nonneg_left (show 1 ≤ x by omega)
    (show (0 : ℤ) ≤ ↑(b+b) by omega)
  rw [mul_one] at hh
  omega

theorem single_back (h : lap (p*b) (join p S E) m) : lap p S m :=
  (step_lap.mp h).single

theorem single_keep (hc : cyclic b E) (h : lap p S m) :
    lap (p*b) (join p S E) m :=
  step_lap.mpr (spanOK.mono h (fun i _ => hc i))

theorem catch_pad (t : Tile p S) (hc : ¬cyclic b E) (h : lap (p*b) (join p S E) m) :
    lap (p+p) S m := by
  obtain ⟨z,hz⟩ := not_forall.mp hc
  exact (step_lap.mp h).hole t hz

theorem pad_back (t : Tile p S) (e : Tile b E)
    (h : lap (p*b+p*b) (join p S E) m) : lap (p+p) S m :=
  (step_pad.mp h).hole t e.missing

theorem pad_keep (t : Tile p S) (he : paired b E) (h : lap (p+p) S m) :
    lap (p*b+p*b) (join p S E) m :=
  step_pad.mpr (lap.fill t h he)

theorem pad_force (t : Tile p S) (h : lap (p*b+p*b) (join p S E) m)
    (hm : m ≤ p+1) : paired b E :=
  (step_pad.mp h).pair t hm

end Erdos332.Radix

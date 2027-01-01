import RadExact

/-! Executable bounded tests. Zero returned by cost means that no finite width works. -/
namespace Erdos332.Radix
open Erdos332.Orbit
set_option autoImplicit false

structure Mask where
  radix : ℕ
  digits : Finset ℕ
  two : 2 ≤ radix
  zero : 0 ∈ digits
  bound : ∀ i ∈ digits, i < radix

def code (a : ℕ → Mask) : System where
  base i := (a i).radix
  digit i := ↑(a i).digits
  two i := (a i).two
  valid i := ⟨(a i).zero, fun h => (a i).bound _ h⟩

namespace Mask

def C (a : Mask) : Bool :=
  decide (∀ i ∈ Finset.range a.radix, ∃ d ∈ a.digits, ∃ c ∈ a.digits, d=i+c ∨ a.radix+d=i+c)

def U (a : Mask) : Bool :=
  decide (∀ i ∈ Finset.range a.radix, ∃ d ∈ a.digits, ∃ c ∈ a.digits, d=i+c ∨ d=i+1+c)

def J (a : Mask) : Bool := decide (∃ i ∈ a.digits, i+1 ∈ a.digits)

def cost (a : Mask) : ℕ := if a.C && a.J then 1 else if a.U then 2 else 0

def integers (a : Mask) : Set ℕ := (code (fun _ => a)).cantor

end Mask
variable (a : ℕ → Mask)

theorem code_C (i : ℕ) : (code a).C i ↔ (a i).C = true := by
  rw [System.C,cyclic_iff ((code a).valid i)]
  simp only [code,Finset.mem_coe,Mask.C,decide_eq_true_iff,Finset.mem_range]

theorem code_U (i : ℕ) : (code a).U i ↔ (a i).U = true := by
  rw [System.U,paired_iff ((code a).valid i)]
  simp only [code,Finset.mem_coe,Mask.U,decide_eq_true_iff,Finset.mem_range]

theorem code_J (i : ℕ) : (code a).J i ↔ (a i).J = true := by
  simp only [System.J,code,touch,Finset.mem_coe,Mask.J,decide_eq_true_iff]

theorem Mask.correct (e : Mask) (m : ℕ) :
    width e.integers m ↔ 0 < e.cost ∧ e.cost ≤ m := by
  let f : ℕ → Mask := fun _ => e
  have h := (code f).trichotomy (m:=m) (fun _ => Iff.rfl) (fun _ => Iff.rfl)
    (fun _ => Iff.rfl)
  rw [code_C,code_U,code_J] at h
  change width (code f).cantor m ↔ _
  rw [h]
  simp only [f,Mask.cost,Bool.and_eq_true]
  cases e.C <;> cases e.J <;> cases e.U <;> simp
  omega

/-- A finite decision for any ultimately periodic directive. -/
def accepts (r p : ℕ) : Bool :=
  let I := Finset.range p
  let c := decide (∀ i ∈ I, (a (r+i)).C = true)
  let j := decide (∃ i ∈ I, (a (r+i)).J = true)
  let u := decide (∀ i ∈ I, (a (r+i)).U = true)
  (c && j) || u

theorem accepts_iff {r p : ℕ} (hp : 0 < p) (he : ∀ i ≥ r, a (i+p) = a i) :
    accepts a r p = true ↔ HasBoundedGaps (D_A (code a).cantor) := by
  have full (Q : Mask → Prop) :
      Beyond (fun i => Q (a i)) ↔ ∀ i < p, Q (a (r+i)) := by
    rw [periodic_beyond (r:=r) hp (fun i hi => by rw [he i hi])]
    constructor
    · exact fun h i hi => h _ (by omega) (by omega)
    intro h i hi hj
    simpa [Nat.add_sub_of_le hi] using h (i-r) (by omega)
  have anyJ : Often (fun i => (a i).J = true) ↔ ∃ i < p, (a (r+i)).J = true := by
    rw [periodic_often (r:=r) hp (fun i hi => by rw [he i hi])]
    constructor
    · rintro ⟨i,hi,hj,h⟩
      exact ⟨i-r,by omega,by rwa [Nat.add_sub_of_le hi]⟩
    rintro ⟨i,hi,h⟩
    exact ⟨r+i,by omega,by omega,h⟩
  have c : (code a).C = (fun i => (a i).C = true) :=
    funext fun i => propext (code_C a i)
  have j : (code a).J = (fun i => (a i).J = true) :=
    funext fun i => propext (code_J a i)
  have u : (code a).U = (fun i => (a i).U = true) :=
    funext fun i => propext (code_U a i)
  rw [System.classify,c,j,u,full (fun e => e.C = true),anyJ,full (fun e => e.U = true)]
  simp only [accepts,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_iff,Finset.mem_range]

end Erdos332.Radix

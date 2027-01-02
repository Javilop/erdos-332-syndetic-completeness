import OvReach

/-! Extend any prefix while barring all new short unsupported differences. -/
namespace Erdos332.Reach
open Set
noncomputable section
open scoped Classical
set_option autoImplicit false

abbrev Part := ℕ × Tape

def clean (S : Set ℤ) (n s : ℕ) (v : Tape) : Prop :=
  ∀ a b, a ∈ ones v → b ∈ ones v → (s ≤ a ∨ s ≤ b) →
    ((a:ℤ)-b).natAbs ≤ n → (a:ℤ)-b ∈ S

def step (S : Set ℤ) (U : Set Tape) (n : ℕ) (p q : Part) : Prop :=
  p.1 < q.1 ∧ agree p.1 p.2 q.2 ∧ inside U q.1 q.2 ∧ clean S n p.1 q.2

theorem extend {P F : Set Tape} {S : Set ℤ} {U : Set Tape}
    (hF : F ⊆ P) (hs : stable P) (hu : IsOpen U) (hp : P ⊆ U) (hc : covers F S)
    (n : ℕ) (p : Part) : ∃ q, step S U n p q := by
  obtain ⟨y,hy,hm⟩ := hc n
  obtain ⟨B,hB⟩ := finite_tail y S n hm
  let L := p.1 + n + 1 + B
  let v : Tape := fun i => if i < p.1 then p.2 i else if L ≤ i then y i else false
  have far : ∀ i ≥ L, y i = v i := by
    intro i hi
    have hl : ¬ i < p.1 := by unfold L at hi;omega
    simp [v,hl,hi]
  have hv := hs y (hF hy) v ⟨L,far⟩
  obtain ⟨l,hl⟩ := has_prefix hu (hp hv)
  refine ⟨(p.1+l+1,v),?_,?_,?_,?_⟩
  · dsimp;omega
  · intro i hi
    change p.2 i = v i
    simp [v,hi]
  · exact fun z hz => hl z (fun i hi => hz i (by dsimp;omega))
  intro a b ha hb he hd
  have sep : ∀ i ∈ ones v, i < p.1 ∨ L ≤ i := by
    intro i hh
    by_contra! h
    change v i = true at hh
    simp [v,not_lt.mpr h.1,not_le.mpr h.2] at hh
  have aa := sep a ha
  have bb := sep b hb
  have eq : L = p.1 + n + 1 + B := rfl
  have la : L ≤ a := by omega
  have lb : L ≤ b := by omega
  exact hB a b ((far a la).trans ha) ((far b lb).trans hb) (by omega) (by omega) hd

theorem chain {P F : Set Tape} {S : Set ℤ} {U : ℕ → Set Tape}
    (hF : F ⊆ P) (hs : stable P) (hu : ∀ n, IsOpen (U n))
    (he : P = ⋂ n, U n) (hc : covers F S) :
    ∃ c : ℕ → Part, ∀ n, step S (U n) n (c n) (c (n+1)) := by
  have hp : ∀ n, P ⊆ U n := fun n x hx => mem_iInter.mp (he ▸ hx) n
  choose f hf using fun n => extend hF hs (hu n) (hp n) hc n
  let c : ℕ → Part := Nat.rec (motive:=fun _ => Part) (0,fun _ => false) f
  exact ⟨c,fun i => hf i (c i)⟩

end
end Erdos332.Reach

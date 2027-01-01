import RadDecision

/-! In particular, constant and periodic directives have exact finite answers. -/
namespace Erdos332.Radix
open Erdos332.Orbit
set_option autoImplicit false

namespace System
variable (s : System)

variable {m : ℕ}

theorem first_F : s.F 0 m ↔ 1 ≤ m := by
  constructor
  · intro h
    obtain ⟨d,_,hl,hr⟩ := h 0
    omega
  intro hm j
  have t := s.valid_tile 0
  have he : s.size 0 = 1 := rfl
  exact ⟨_,mark.zero t j,by rw [he,Nat.cast_one,one_mul],
    by rw [he,Nat.cast_one,one_mul];omega⟩

theorem first_G : s.G 0 m ↔ 2 ≤ m := by
  constructor
  · intro h
    obtain ⟨d,⟨a,ha,c,hc,x,_,he⟩,hl,hr⟩ := h 1
    have ha' : a=0 := ha
    have hc' : c=0 := hc
    rw [size,Nat.cast_add,Nat.cast_one,add_mul,one_mul] at he
    omega
  intro hm
  have t := s.valid_tile 0
  intro j
  obtain ⟨d,hd,hl,hr⟩ := lap.trivialBound (t.pad (Nat.le_add_right _ _)) j
  have he : s.size 0 = 1 := rfl
  exact ⟨d,hd,hl,by omega⟩

theorem trichotomy (eC : ∀ i, s.C i ↔ s.C 0) (eU : ∀ i, s.U i ↔ s.U 0)
    (eJ : ∀ i, s.J i ↔ s.J 0) :
    width s.cantor m ↔
      (s.C 0 ∧ s.J 0 ∧ 1 ≤ m) ∨ (s.U 0 ∧ 2 ≤ m) := by
  have cj (h : s.C 0 ∧ s.J 0) : From s.C 0 ∧ Often s.J :=
    ⟨fun i _ => (eC i).mpr h.1,fun i => ⟨i,le_rfl,(eJ i).mpr h.2⟩⟩
  have u (h : s.U 0) : From s.U 0 := fun i _ => (eU i).mpr h
  constructor
  · intro hw
    by_cases h : s.C 0 ∧ s.J 0
    · exact Or.inl ⟨h.1,h.2,s.first_F.mp (s.all_F hw 0)⟩
    have hn : ¬(Beyond s.C ∧ Often s.J) := by
      rintro ⟨⟨n,hc⟩,hj⟩
      obtain ⟨i,_,hi⟩ := hj 0
      exact h ⟨(eC n).mp (hc _ le_rfl),(eJ i).mp hi⟩
    have hg := s.need_padded hn hw
    exact Or.inr ⟨(eU m).mp (s.force hg m le_rfl),s.first_G.mp (hg 0)⟩
  rintro (⟨hc,hj,hm⟩|⟨hu,hm⟩)
  · have hh := cj ⟨hc,hj⟩
    exact (s.one_lap hh.1 hh.2).mpr (s.first_F.mpr hm)
  exact s.padded_suffices (u hu) (s.first_G.mpr hm)

end System

theorem periodic_beyond {P : ℕ → Prop} {r p : ℕ} (hp : 0 < p)
    (he : ∀ i ≥ r, P (i+p) ↔ P i) :
    Beyond P ↔ ∀ i, r ≤ i → i < r+p → P i := by
  constructor
  · rintro ⟨n,hn⟩ i hi _
    have step (k : ℕ) : P (i+p*k) ↔ P i := by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Nat.mul_succ,←add_assoc]
        exact (he _ (by omega)).trans ih
    have hl := Nat.le_mul_of_pos_left n hp
    exact (step n).mp (hn _ (by omega))
  intro h
  refine ⟨r,?_⟩
  intro i
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    intro hi
    by_cases hk : i < r+p
    · exact h i hi hk
    have hh := (he (i-p) (by omega)).mpr (ih _ (by omega) (by omega))
    rwa [Nat.sub_add_cancel (by omega)] at hh

theorem periodic_often {P : ℕ → Prop} {r p : ℕ} (hp : 0 < p)
    (he : ∀ i ≥ r, P (i+p) ↔ P i) :
    Often P ↔ ∃ i, r ≤ i ∧ i < r+p ∧ P i := by
  have hn := periodic_beyond (P:=fun i => ¬P i) hp
    (r:=r) (fun i hi => not_congr (he i hi))
  constructor
  · intro h
    by_contra hb
    obtain ⟨k,hk⟩ := hn.mpr (fun i hi hi' hpi => hb ⟨i,hi,hi',hpi⟩)
    obtain ⟨i,hi,hpi⟩ := h k
    exact hk i hi hpi
  rintro ⟨i,hi,hi',hpi⟩
  by_contra h
  exact hn.mp (not_often h) i hi hi' hpi

end Erdos332.Radix

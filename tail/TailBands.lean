import TailPack

namespace Erdos332.Quota.Law.Fixed.Inspection.Tail
set_option autoImplicit false

/-! Cut a long interval into well separated pieces, each with a
strict surplus over density p/q even after padding by R sites. -/
open Finset
open scoped Classical
variable {A : Set ℕ} {a b p R q n : ℕ}

def cost (p q R : ℕ) := p*R + q + q*R

def overflow (A : Set ℕ) (p q r a b : ℕ) :=
  q * hits A a + p*b + r < q * hits A b + p*a

theorem earliest (hab : a ≤ b) (h : overflow A p q (p*R) a b) :
    ∃ c, a ≤ c ∧ c ≤ b ∧ overflow A p q (p*R) a c ∧
        q * hits A c + p*a ≤ q * hits A a + p*c + p*R + q := by
  let P (c : ℕ) := a ≤ c ∧ overflow A p q (p*R) a c
  have he : ∃ c, P c := ⟨b,hab,h⟩
  let c := Nat.find he
  have hc : P c := Nat.find_spec _
  have hu : c ≤ b := Nat.find_min' he ⟨hab,h⟩
  have hp : a < c := lt_of_le_of_ne hc.1 (by
    intro eq
    have hh := hc.2
    unfold overflow at hh
    rw [eq] at hh
    omega)
  have hn : ¬overflow A p q (p*R) a (c-1) :=
    fun ht => Nat.find_min he (show c-1 < c by omega) ⟨by omega,ht⟩
  have ht := Nat.mul_le_mul_left q (hits_loss A (Nat.sub_le c 1))
  rw [show c-(c-1) = 1 by omega,Nat.mul_add,Nat.mul_one] at ht
  unfold overflow at hn
  have := Nat.mul_le_mul_left p (Nat.sub_le c 1)
  exact ⟨c,hc.1,hu,hc.2,by omega⟩

theorem cut (hab : a ≤ b) (h : overflow A p q (p*R+(n+1)*cost p q R) a b) :
    ∃ c, a ≤ c ∧ c+R ≤ b ∧ overflow A p q (p*R) a c ∧
        overflow A p q (p*R+n*cost p q R) (c+R) b := by
  have h' := h
  unfold overflow at h'
  rw [Nat.succ_mul] at h'
  obtain ⟨c,hl,hu,ho,hx⟩ := earliest hab (show overflow A p q (p*R) a b by unfold overflow; omega)
  have hc : c+R ≤ b := by
    by_contra! hsmall
    have hm := Nat.mul_le_mul_left q
      ((hits_loss A hu).trans (show hits A c + (b-c) ≤ hits A c + R by omega))
    rw [Nat.mul_add] at hm
    have := Nat.mul_le_mul_left p hu
    unfold cost at h'
    omega
  have hm := Nat.mul_le_mul_left q (hits_loss A (Nat.le_add_right c R))
  rw [Nat.add_sub_cancel_left,Nat.mul_add] at hm
  refine ⟨c,hl,hc,ho,?_⟩
  have := Nat.mul_le_mul_left p (Nat.le_add_right c R)
  unfold overflow cost at *
  omega

def chunk (X : Finset ℕ) (p q R : ℕ) :=
  ∃ a b : ℕ, a ≤ b ∧ (∀ x ∈ X, a ≤ x ∧ x < b) ∧ p*b+p*R < p*a+q*X.card

theorem has_point {X : Finset ℕ} (h : chunk X p q R) : X.Nonempty := by
  obtain ⟨a,b,hl,_,hc⟩ := h
  by_contra hn
  rw [not_nonempty_iff_eq_empty.mp hn,card_empty,Nat.mul_zero] at hc
  have := Nat.mul_le_mul_left p hl
  omega

def bands (A : Set ℕ) (a b p q R n : ℕ) (X : ℕ → Finset ℕ) :=
  (∀ i < n, chunk (X i) p q R ∧ ∀ x ∈ X i, a ≤ x ∧ x+R < b ∧ x ∈ A) ∧
    ∀ i j, i < j → j < n → ∀ x ∈ X i, ∀ y ∈ X j, x+R < y

theorem divide (hab : a ≤ b) (h : overflow A p q (p*R+n*cost p q R) a b) :
    ∃ X, bands A a b p q R n X := by
  induction n generalizing a with
  | zero => exact ⟨fun _ => ∅,by simp [bands]⟩
  | succ n ih =>
    obtain ⟨c,h1,h2,h3,h4⟩ := cut hab h
    obtain ⟨X,hx,hy⟩ := ih h2 h4
    let B := (Ico a c).filter (· ∈ A)
    have hb (x : ℕ) (h : x ∈ B) : a ≤ x ∧ x < c ∧ x ∈ A := by
      obtain ⟨hu,ha⟩ := mem_filter.mp h
      exact ⟨(mem_Ico.mp hu).1,(mem_Ico.mp hu).2,ha⟩
    have hd : chunk B p q R := by
      unfold overflow at h3
      rw [hits_split A h1,Nat.mul_add] at h3
      refine ⟨a,c,h1,fun x he => ⟨(hb x he).1,(hb x he).2.1⟩,?_⟩
      unfold B
      omega
    let Y : ℕ → Finset ℕ := Nat.rec B (fun i _ => X i)
    refine ⟨Y,fun i hi => ?_,fun i j hij hj x hxl y hyl => ?_⟩
    · cases i with
      | zero =>
        refine ⟨hd,fun x h => ?_⟩
        obtain ⟨hl,hu,ha⟩ := hb x h
        exact ⟨hl,by omega,ha⟩
      | succ i =>
        refine ⟨(hx i (by omega)).1,fun x h => ?_⟩
        obtain ⟨hl,hu⟩ := (hx i (by omega)).2 x h
        exact ⟨by omega,hu⟩
    cases j with
    | zero => omega
    | succ j =>
      cases i with
      | zero =>
        have := (hb _ hxl).2.1
        have := ((hx j (by omega)).2 _ hyl).1
        omega
      | succ i => exact hy i j (by omega) (by omega) x hxl y hyl

end Erdos332.Quota.Law.Fixed.Inspection.Tail

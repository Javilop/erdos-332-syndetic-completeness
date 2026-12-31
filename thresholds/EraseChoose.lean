import ErasePack

/-! Select the first successful finite candidate, with a fixed unconditioned fallback. -/
namespace Erdos332.Quota.Erase
open Finset
open scoped Classical
set_option autoImplicit false

def unpack (n : ℕ) := (Encodable.decode n : Option (Finset ℕ)).getD ∅

theorem packed_id (X : Finset ℕ) : unpack (Encodable.encode X) = X := by
  simp only [unpack,Encodable.encodek,Option.getD_some]

noncomputable def pick (P : Finset ℕ → Prop) : Finset ℕ :=
  if h : ∃ n, P (unpack n) then unpack (Nat.find h) else ∅

noncomputable def best (P S : Finset ℕ → Prop) : Finset ℕ :=
  if ∃ X, P X ∧ S X then pick (fun X => P X ∧ S X) else pick P

variable {P Q S : Finset ℕ → Prop}

theorem can_unpack (h : ∃ X, P X) : ∃ n, P (unpack n) := by
  obtain ⟨X,hx⟩ := h
  exact ⟨Encodable.encode X,by rw [packed_id];exact hx⟩

theorem pick_spec (h : ∃ X, P X) : P (pick P) := by
  rw [pick,dite_eq_left (can_unpack h)]
  exact Nat.find_spec (can_unpack h)

theorem best_spec (h : ∃ X, P X) : P (best P S) ∧ ((∃ X, P X ∧ S X) → S (best P S)) := by
  by_cases hh : ∃ X, P X ∧ S X
  · rw [best,ite_eq_left hh]
    have := pick_spec (P := fun X => P X ∧ S X) hh
    exact ⟨this.1,fun _ => this.2⟩
  rw [best,ite_eq_right hh]
  exact ⟨pick_spec h,fun hh' => False.elim (hh hh')⟩

theorem pick_same (h : ∃ X, P X) (hq : ∀ X, Q X → P X) (hs : Q (pick P)) :
    pick Q = pick P := by
  have hh := can_unpack h
  have hq' := can_unpack (show ∃ X, Q X from ⟨_,hs⟩)
  rw [pick,dite_eq_left hh] at hs
  rw [pick,dite_eq_left hq',pick,dite_eq_left hh]
  exact congrArg unpack (le_antisymm (Nat.find_min' hq' hs)
    (Nat.find_min' hh (hq _ (Nat.find_spec hq'))))

theorem best_same (h : ∃ X, P X) (hq : ∀ X, Q X → P X) (hs : Q (best P S)) :
    best Q S = best P S := by
  by_cases hh : ∃ X, P X ∧ S X
  · have hs' := (best_spec (S := S) h).2 hh
    rw [best,ite_eq_left (show ∃ X, Q X ∧ S X from ⟨_,hs,hs'⟩),best,ite_eq_left hh]
    apply pick_same hh (fun X h' => ⟨hq X h'.1,h'.2⟩)
    rw [best,ite_eq_left hh] at hs hs'
    exact ⟨hs,hs'⟩
  have hn : ¬∃ X, Q X ∧ S X := by
    rintro ⟨X,h1,h2⟩
    exact hh ⟨X,hq _ h1,h2⟩
  rw [best,ite_eq_right hn,best,ite_eq_right hh]
  rw [best,ite_eq_right hh] at hs
  exact pick_same h hq hs

def initial (A : Set ℕ) (n : ℕ) : Set ℕ := {x | x ∈ A ∧ x < n}

theorem best_limit {A : Set ℕ} (ha : cofinal A) (u s l : ℕ) (S : Finset ℕ → Prop) :
    ∃ N, ∀ n ≥ N, best (eligible (initial A n) u s l) S = best (eligible A u s l) S := by
  let X := best (eligible A u s l) S
  obtain ⟨⟨hx,he,hl⟩,_⟩ := best_spec (S := S) (fallback ha u s l)
  refine ⟨X.sup id + 1,fun n hn => best_same (fallback ha u s l) ?_ ?_⟩
  · rintro Y ⟨hy,h1,h2⟩
    exact ⟨fun y a => ⟨(hy y a).1.1,(hy y a).2⟩,h1,h2⟩
  refine ⟨fun x h => ⟨⟨(hx x h).1,?_⟩,(hx x h).2⟩,he,hl⟩
  have : x ≤ X.sup id := le_sup (f := id) (show x ∈ X from h)
  omega

end Erdos332.Quota.Erase

import RadPanel
import RadTrace

/-! The two circle costs bracket the scale optima without classifying recurring differences. -/
namespace Erdos332.Radix
open Erdos332.Orbit hiding circle
set_option autoImplicit false

variable {p m h i : ℕ} {S A B : Set ℕ} {u v : Prop}

theorem Tile.cell (t : Tile p S) {a : ℕ} (ha : a < p) :
    p*i+a ∈ join p S B ↔ i ∈ B ∧ a ∈ S := by
  rw [t.split,Nat.add_comm,Nat.add_mul_div_left _ _ t.pos,Nat.div_eq_of_lt ha,
    Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt ha,zero_add]

theorem Tile.neighbors (t : Tile p S) (hu : i ∈ B ↔ u) (hv : i+1 ∈ B ↔ v) :
    panel (join p S B) p S u v := by
  refine ⟨p*i,fun a ha => ?_⟩
  rw [←Nat.mul_succ,t.cell ha,t.cell ha,hu,hv]
  exact ⟨Iff.rfl,Iff.rfl⟩

theorem Tile.single_model (t : Tile p S) (ha : touch B) (hh : h < p) (l : lap p S m) :
    test (bit (join p S B)) h m := by
  obtain ⟨i,hi,hj⟩ := ha
  exact l.realize t ((t.neighbors (iff_true_intro hi) (iff_true_intro hj)).single t hh)

theorem Tile.double_model (t : Tile p S) (hna : ¬touch B) (hb : ∃ i ∈ B, 0 < i)
    (hh : h < p) (l : lap (p+p) S m) : test (bit (join p S B)) h m := by
  obtain ⟨i,hi,hp⟩ := hb
  have hm : i-1 ∉ B := fun h => hna ⟨i-1,h,by rwa [Nat.sub_add_cancel hp]⟩
  have hn : i+1 ∉ B := fun h => hna ⟨i,hi,h⟩
  have he : i-1+1 ∈ B := by rwa [Nat.sub_add_cancel hp]
  exact l.realize (t.pad (Nat.le_add_right p p))
    ((t.neighbors (iff_true_intro hi) (iff_false_intro hn)).double t
      (t.neighbors (iff_false_intro hm) (iff_true_intro he)) hh)

theorem Tile.single_obstruction (t : Tile p S) (ht : test (bit (join p S B)) p m) :
    lap p S m :=
  (joined_single p S B).bound t (by rwa [zero_add])

theorem Tile.double_obstruction (t : Tile p S) (hna : ¬touch B)
    (ht : test (bit (join p S B)) (p+p) m) : lap (p+p) S m :=
  (joined_double t hna).bound (t.pad (Nat.le_add_right p p)) (by rwa [zero_add])

open scoped Classical in
/-- Exact sandwich at a single occupied-tile scale. -/
theorem squeeze (t : Tile p S) (hb : ∃ i ∈ B, 0 < i) (hh : h < p) :
    let r := if touch B then p else p+p
    (test (bit (join p S B)) r m → lap r S m) ∧
    (lap r S m → test (bit (join p S B)) h m) := by
  classical
  by_cases ha : touch B
  · simpa [ha] using And.intro (t.single_obstruction (B:=B) (m:=m)) (t.single_model ha hh (m:=m))
  simpa [ha] using And.intro (t.double_obstruction ha (m:=m)) (t.double_model ha hb hh (m:=m))

end Erdos332.Radix

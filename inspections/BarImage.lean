import BarLanes

namespace Erdos332.Quota.Law.Fixed.Inspection
set_option autoImplicit false

/-! Positive closure of the range of an arbitrary computable system
of pairs. Infinite choices are eliminated by finite compactness. -/
open Primrec

abbrev Pattern := Tape → ℕ → ℕ
def causal (r : Pattern) :=
  ∀ (b d : Tape) j, (∀ i ≤ j, b i = d i) → r b j = r d j

def under (r : Pattern) (a b : Tape) (n : ℕ) :=
  ∀ i < n, (anchor i < n → a (anchor i) = true) ∧
    (anchor i + r b i < n → a (anchor i + r b i) = true)

def containsPath (r : Pattern) (a : Tape) :=
  ∃ b : Tape, ∀ i, a (anchor i) = true ∧ a (anchor i + r b i) = true

variable {r : Pattern}

theorem under_mono {a b : Tape} {n N : ℕ} (h : n ≤ N)
    (hu : under r a b N) : under r a b n := by
  intro i hi
  obtain ⟨hl,hr⟩ := hu i (by omega)
  exact ⟨fun h => hl (by omega),fun h => hr (by omega)⟩

theorem under_eq (hr : causal r) {a b d : Tape} {n : ℕ}
    (h : ∀ i < n, b i = d i) : under r a b n ↔ under r a d n := by
  apply forall_congr'
  intro i
  apply forall_congr'
  intro hi
  rw [hr b d i (fun j hj => h j (by omega))]

theorem finite_path (hr : causal r) (a : Tape) :
    containsPath r a ↔ ∀ n, ∃ b, under r a b n := by
  constructor
  · rintro ⟨b,hb⟩ n
    exact ⟨b,fun i _ => ⟨fun _ => (hb i).1,fun _ => (hb i).2⟩⟩
  intro h
  let U (n : ℕ) := {b | ¬ under r a b n}
  by_contra hn
  have hc : Set.univ ⊆ ⋃ n, U n := by
    intro b _
    apply Set.mem_iUnion.mpr
    by_contra! hh
    apply hn
    refine ⟨b,fun i => ?_⟩
    let N := anchor i + r b i + i + 1
    have hu : under r a b N := not_not.mp (hh N)
    have he := hu i (by unfold N;omega)
    exact ⟨he.1 (by unfold N;omega),he.2 (by unfold N;omega)⟩
  have ho (n : ℕ) : IsOpen (U n) :=
    open_local n (fun _ _ h' => mt (under_eq hr h').mpr)
  have hi {i j : ℕ} (hij : i ≤ j) : U i ⊆ U j := fun _ h' => mt (under_mono hij) h'
  obtain ⟨n,hn'⟩ := isCompact_univ.elim_directed_cover U ho hc
    (fun i j => ⟨max i j,hi (le_max_left ..),hi (le_max_right ..)⟩)
  obtain ⟨b,hb⟩ := h n
  exact hn' (Set.mem_univ b) hb

def checkPoint (n : ℕ) (u : List ℕ) (x : ℕ) :=
  decide (n ≤ x) || contains u x

def monitor (r : Pattern) (n : ℕ) (u : List ℕ) :=
  (allInputs n).any fun v =>
    (List.range n).all fun i => checkPoint n u (anchor i) &&
      checkPoint n u (anchor i + r (contains v) i)

theorem check_point (a : Tape) (n x : ℕ) :
    checkPoint n (snapshot a n) x = true ↔ (x < n → a x = true) := by
  simp only [checkPoint,Bool.or_eq_true,decide_eq_true_eq,observed]
  by_cases hx : x < n
  · simp [hx,not_le.mpr hx]
  simp [hx,le_of_not_gt hx]

theorem monitor_ok (hr : causal r) (a : Tape) :
    holds (monitor r) a ↔ containsPath r a := by
  rw [finite_path hr]
  simp only [holds,monitor,List.any_eq_true,List.all_eq_true,List.mem_range,
    Bool.and_eq_true,check_point]
  apply forall_congr'
  intro n
  constructor
  · rintro ⟨v,_,hv⟩
    exact ⟨contains v,hv⟩
  rintro ⟨b,hb⟩
  refine ⟨snapshot b n,listed ..,(under_eq hr ?_).mp hb⟩
  intro i hi
  exact Bool.eq_iff_iff.mpr ((observed ..).trans (and_iff_right hi)).symm

theorem panchor : Primrec anchor := by
  have h := nat_add.comp Primrec.id (const 2)
  exact (nat_mul.comp (nat_mul.comp h h) h).of_eq fun i => by simp [anchor,pow_succ]

theorem pmonitor (h : Primrec₂ (fun l n => r (contains l) n)) :
    Primrec₂ (monitor r) := by
  let check (p : ((ℕ × List ℕ) × List ℕ) × ℕ) (x : ℕ) := checkPoint p.1.1.1 p.1.1.2 x
  have hc : Primrec₂ check :=
    to₂ <| Primrec.or.comp (nat_le.decide.comp (fst.comp (fst.comp (fst.comp fst))) snd)
      (pcontains.comp (snd.comp (fst.comp (fst.comp fst))) snd)
  have hh : Primrec₂ (fun p : (ℕ × List ℕ) × List ℕ => fun i =>
      checkPoint p.1.1 p.1.2 (anchor i) &&
      checkPoint p.1.1 p.1.2 (anchor i + r (contains p.2) i)) :=
    to₂ <| Primrec.and.comp (hc.comp Primrec.id (panchor.comp snd))
      (hc.comp Primrec.id (nat_add.comp (panchor.comp snd) (h.comp (snd.comp fst) snd)))
  exact (list_any (palInputs.comp fst) (list_all (list_range.comp (fst.comp fst)) hh).to₂).to₂

end Erdos332.Quota.Law.Fixed.Inspection

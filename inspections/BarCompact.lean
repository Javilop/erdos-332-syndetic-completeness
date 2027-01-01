import BarSound

namespace Erdos332.Quota.Law.Fixed.Inspection
set_option autoImplicit false

/-! The finite table is determined on every hypothesis, including
unsound ones. Only its stopping property depends on soundness. -/

def surviving (P : Sensor) (a : Tape) (b : ℕ) :=
  ∀ n ≤ b, P n (snapshot a n) = true

def forced (P : Sensor) (l : Batch) (b : ℕ) :=
  ∀ a, surviving P a b → success a l b

def compiles (P : Sensor) (T : Plan) :=
  ∀ l b, T l b = true ↔ forced P l b

def questions (f : ℕ → ℕ) (n : ℕ) : Batch :=
  (List.range n).map fun i => (i,f i)

theorem asked {f : ℕ → ℕ} {n : ℕ} {q : Request} :
    q ∈ questions f n ↔ q.1 < n ∧ q.2 = f q.1 := by
  rcases q with ⟨i,t⟩
  simp [questions,eq_comm]

variable {P : Sensor} {T : Plan} {l : Batch}

theorem inherited (ht : compiles P T) {a : Tape} (ha : holds P a) : passes T a :=
  fun l b hb => (ht l b).mp hb a (fun i _ => ha i)

theorem survives_less {a : Tape} {b B : ℕ} (h : b ≤ B)
    (hu : surviving P a B) : surviving P a b :=
  fun n hn => hu n (le_trans hn h)

theorem compact_step (P : Sensor) (l : ℕ → Batch)
    (hl : ∀ i j, i ≤ j → l i ⊆ l j)
    (h : ∀ a, holds P a → ∃ n, success a (l n) n) :
    ∃ b, forced P (l b) b := by
  let U (b : ℕ) : Set Tape := {a | surviving P a b → success a (l b) b}
  have ho (b : ℕ) : IsOpen (U b) := by
    refine open_local b ?_
    intro a d he ha hd
    have hu : surviving P a b := by
      intro i hi
      rw [snapshot_same (d := d) (fun j hj => he j (lt_of_lt_of_le hj hi))]
      exact hd i hi
    have hh := ha hu
    simpa only [success,snapshot_same he] using hh
  have hc : Set.univ ⊆ ⋃ b, U b := by
    intro a _
    apply Set.mem_iUnion.mpr
    by_cases ha : holds P a
    · obtain ⟨n,hn⟩ := h a ha
      exact ⟨n,fun _ => hn⟩
    unfold holds at ha
    obtain ⟨n,hn⟩ := not_forall.mp ha
    exact ⟨n,fun hu => False.elim (hn (hu n le_rfl))⟩
  have hi {i j : ℕ} (hij : i ≤ j) : U i ⊆ U j :=
    fun _ ha hu => success_mono (hl _ _ hij) hij (ha (survives_less hij hu))
  obtain ⟨b,hb⟩ := isCompact_univ.elim_directed_cover U ho hc
    (fun i j => ⟨max i j,hi (le_max_left ..),hi (le_max_right ..)⟩)
  exact ⟨b,fun a => hb (Set.mem_univ a)⟩

theorem batch_exact (P : Sensor) (l : Batch) :
    (∃ b, forced P l b) ↔ ∀ a, holds P a → ∃ q ∈ l, ∃ c, covers a q c := by
  constructor
  · rintro ⟨b,hb⟩ a ha
    obtain ⟨q,hq,c,_,hw⟩ := hb a (fun n _ => ha n)
    exact ⟨q,hq,c,now hw⟩
  intro h
  apply compact_step P (fun _ => l) (fun _ _ _ => List.Subset.refl _)
  intro a ha
  obtain ⟨q,hq,c,hc⟩ := h a ha
  obtain ⟨b,hb,hw⟩ := by_deadline hc
  exact ⟨b,q,hq,c,hb,hw⟩

theorem normal (ht : compiles P T) : secure P ↔ stops T := by
  refine ⟨?_,fun h a ha => enough h (inherited ht ha)⟩
  intro h f
  have hl (i j : ℕ) (hij : i ≤ j) : questions f i ⊆ questions f j := by
    intro q hq
    exact asked.mpr (And.imp_left (fun h => lt_of_lt_of_le h hij) (asked.mp hq))
  have hs (a : Tape) (ha : holds P a) :
      ∃ n, success a (questions f n) n := by
    obtain ⟨_ | i,hi,hw⟩ := h a ha
    · omega
    obtain ⟨c,hc⟩ := (all_depths a i).mp hw (f i)
    obtain ⟨b,hb,hu⟩ := by_deadline hc
    exact ⟨b+i+1,(i,f i),asked.mpr ⟨by simp,rfl⟩,c,by omega,later (by omega) hu⟩
  obtain ⟨b,hb⟩ := compact_step P _ hl hs
  exact ⟨questions f b,b,fun _ hq => (asked.mp hq).2,(ht _ _).mpr hb⟩

end Erdos332.Quota.Law.Fixed.Inspection

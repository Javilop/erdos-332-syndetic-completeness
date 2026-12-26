import Reduction

/-! All countable unions of countable intersections of opens on Cantor space
reduce continuously to the syndeticity locus. The prefix argument follows
the method of Column.lean for #338, with one first success per finite test. -/
noncomputable section
namespace Erdos332
open Set
open scoped Classical

def SigmaThree (P : Set Tape) : Prop :=
  ∃ U : ℕ → ℕ → Set Tape, (∀ m n, IsOpen (U m n)) ∧ ∀ x, x ∈ P ↔ ∃ m, ∀ n, x ∈ U m n

def PiThree (P : Set Tape) : Prop := SigmaThree Pᶜ

theorem sigma_locus : SigmaThree locus := by
  obtain ⟨e,he⟩ := exists_surjective_nat (ℕ × ℤ)
  refine ⟨fun m n => {x | window (ones x) (m+1) (e n).1 (e n).2},
    fun _ _ => window_open _ _ _, fun x => ?_⟩
  rw [upper]
  simp only [mem_iUnion, mem_iInter, mem_ofPred_eq]
  constructor
  · rintro ⟨m,hm⟩
    exact ⟨m,fun n => hm _ _⟩
  · rintro ⟨m,hm⟩
    refine ⟨m,fun N z => ?_⟩
    obtain ⟨n,hn⟩ := he (N,z)
    have h := hm n
    rwa [hn] at h

def agree (s : ℕ) (x y : Tape) := ∀ n < s, x n = y n

theorem cylinder_open (s : ℕ) (x : Tape) : IsOpen {y : Tape | agree s x y} := by
  have he : {y : Tape | agree s x y} =
      ⋂ n ∈ (Finset.range s : Set ℕ), (fun y : Tape => y n) ⁻¹' {x n} := by
    ext y
    simp [agree, eq_comm]
  rw [he]
  exact Set.Finite.isOpen_biInter (Finset.range s).finite_toSet
    fun n _ => (isOpen_discrete ({x n} : Set Bool)).preimage (continuous_apply n)

def inside (U : Set Tape) (s : ℕ) (x : Tape) : Prop := ∀ y, agree s x y → y ∈ U

theorem has_prefix {U : Set Tape} (ho : IsOpen U) {x : Tape} (h : x ∈ U) :
    ∃ s, inside U s x := by
  rw [isOpen_pi_iff] at ho
  obtain ⟨I, u, hu, hs⟩ := ho x h
  refine ⟨I.sup id + 1, ?_⟩
  intro y he
  apply hs
  intro i hi
  have hi' : i ∈ I := hi
  have hi'' : i ≤ I.sup id := Finset.le_sup (f := id) hi'
  rw [← he i (by omega)]
  exact (hu i hi').2

theorem inside_iff {s t : ℕ} {x y : Tape} {U : Set Tape} (h : agree s x y) (ht : t ≤ s) :
    inside U t x ↔ inside U t y :=
  ⟨fun f z hz => f z fun i hi => (h i (hi.trans_le ht)).trans (hz i hi),
   fun f z hz => f z fun i hi => (h i (hi.trans_le ht)).symm.trans (hz i hi)⟩

def firstHit (U : Set Tape) (s : ℕ) (x : Tape) : Prop :=
  inside U s x ∧ ∀ t < s, ¬ inside U t x

theorem first_unique {U : Set Tape} {s t : ℕ} {x : Tape} (h : firstHit U s x)
    (k : firstHit U t x) : s = t := by
  rcases lt_trichotomy s t with hl|he|hg
  · exact (k.2 _ hl h.1).elim
  · exact he
  · exact (h.2 _ hg k.1).elim

theorem hit_continuous (U : Set Tape) (s : ℕ) :
    Continuous (fun x => decide (firstHit U s x)) := by
  rw [continuous_discrete_rng]
  intro b
  rw [isOpen_iff_forall_mem_open]
  intro x hx
  refine ⟨{y | agree s x y}, ?_, cylinder_open s x, fun _ _ => rfl⟩
  intro y hy
  have iff : firstHit U s x ↔ firstHit U s y := by
    unfold firstHit
    refine and_congr (inside_iff hy le_rfl) ?_
    exact forall_congr' fun t => forall_congr' fun ht => not_congr (inside_iff hy ht.le)
  change decide (firstHit U s y) = b
  simpa only [← propext iff] using (show decide (firstHit U s x) = b from hx)

def tests (U : ℕ → ℕ → Set Tape) (m n : ℕ) : Set Tape :=
  ⋂ i ∈ Iic n, U m i

def pulse (U : ℕ → ℕ → Set Tape) (x : Tape) : MatrixBits :=
  fun mn => decide (firstHit (tests U mn.1 (Nat.unpair mn.2).1) (Nat.unpair mn.2).2 x)

theorem pulse_continuous (U : ℕ → ℕ → Set Tape) : Continuous (pulse U) :=
  continuous_pi fun _ => hit_continuous _ _

theorem pulse_frequent {U : ℕ → ℕ → Set Tape} (ho : ∀ i j, IsOpen (U i j)) (m : ℕ) (x : Tape) :
    frequent (pulse U x) m ↔ ∀ n, x ∈ U m n := by
  constructor
  · intro h n
    have cap : ∀ i, ∃ b, ∀ s, firstHit (tests U m i) s x → Nat.pair i s ≤ b := by
      intro i
      by_cases hh : ∃ t, firstHit (tests U m i) t x
      · obtain ⟨t,ht⟩ := hh
        exact ⟨Nat.pair i t, fun s hs => le_of_eq (by rw [first_unique hs ht])⟩
      · exact ⟨0,fun s hs => (hh ⟨s,hs⟩).elim⟩
    choose b hb using cap
    obtain ⟨B,hB⟩ := ((finite_Iic n).image b).bddAbove
    obtain ⟨k,hk,hx⟩ := h (B+1)
    have hit : firstHit (tests U m (Nat.unpair k).1) (Nat.unpair k).2 x := of_decide_eq_true hx
    have hn : n ≤ (Nat.unpair k).1 := by
      by_contra! hlt
      have bn : b (Nat.unpair k).1 ≤ B := hB ⟨_,hlt.le,rfl⟩
      have hh := (hb _ _ hit).trans bn
      rw [Nat.pair_unpair] at hh
      omega
    exact mem_iInter₂.mp (hit.1 x (fun _ _ => rfl)) n hn
  · intro h n
    have op : IsOpen (tests U m n) :=
      (finite_Iic n).isOpen_biInter fun i _ => ho m i
    have good : x ∈ tests U m n := mem_iInter₂.mpr fun i _ => h i
    have ex := has_prefix op good
    have hit : firstHit (tests U m n) (Nat.find ex) x := ⟨Nat.find_spec ex,fun _ => Nat.find_min ex⟩
    refine ⟨Nat.pair n (Nat.find ex),Nat.left_le_pair _ _,?_⟩
    simpa [pulse] using hit

theorem universal {P : Set Tape} (h : SigmaThree P) (p : ℕ → ℕ) :
    ∃ f : Tape → MatrixBits, Continuous f ∧
      ∀ x, (f x ∈ S₃ ↔ x ∈ P) ∧ (output p (f x) ∈ locus ↔ x ∈ P) := by
  obtain ⟨U,ho,hU⟩ := h
  refine ⟨pulse U,pulse_continuous U,fun x => ?_⟩
  have step : pulse U x ∈ S₃ ↔ x ∈ P := by
    rw [hU]
    exact exists_congr fun m => pulse_frequent ho m x
  exact ⟨step,(reduction p _).trans step⟩

theorem sigma_complete : SigmaThree locus ∧ ∀ P : Set Tape, SigmaThree P →
    ∃ f : Tape → Tape, Continuous f ∧ f ⁻¹' locus = P := by
  refine ⟨sigma_locus,fun P hp => ?_⟩
  obtain ⟨f,hf,h⟩ := universal hp (fun _ => 0)
  exact ⟨_,(continuous_output _).comp hf,Set.ext fun x => (h x).2⟩

end Erdos332

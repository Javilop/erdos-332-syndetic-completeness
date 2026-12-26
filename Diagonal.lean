import Borel

/-! A diagonal argument for strictness and the obstruction to simple
sufficient conditions. No Borel hierarchy separation theorem is assumed. -/
noncomputable section
namespace Erdos332
open Set
open scoped Classical

abbrev Word := (s : ℕ) × (Fin s → Bool)
abbrev Address := ℕ × ℕ × Word
def cylinder (w : Word) : Set Tape := {x | ∀ i : Fin w.1, x i = w.2 i}

theorem word_open (w : Word) : IsOpen (cylinder w) := by
  rw [isOpen_iff_forall_mem_open]
  intro x hx
  refine ⟨{y | agree w.1 x y},?_,cylinder_open _ _,fun _ _ => rfl⟩
  intro y hy i
  exact (hy i i.isLt).symm.trans (hx i)

theorem subword {U : Set Tape} {x : Tape} (ho : IsOpen U) (hx : x ∈ U) :
    ∃ w, x ∈ cylinder w ∧ cylinder w ⊆ U := by
  obtain ⟨s,hs⟩ := has_prefix ho hx
  refine ⟨⟨s,fun i => x i⟩,fun _ => rfl,?_⟩
  intro y hy
  exact hs y fun n hn => (hy ⟨n,hn⟩).symm

def evalOpen (e : Address → ℕ) (m n : ℕ) : Set Tape :=
  {x | ∃ w : Word, x (e (m,n,w)) = true ∧ x ∈ cylinder w}

def diagonal (e : Address → ℕ) : Set Tape :=
  {x | ∃ m, ∀ n, x ∈ evalOpen e m n}

theorem sigma_diagonal (e : Address → ℕ) : SigmaThree (diagonal e) := by
  refine ⟨evalOpen e,?_,fun _ => Iff.rfl⟩
  intro m n
  rw [isOpen_iff_forall_mem_open]
  rintro x ⟨w,hw,hc⟩
  have op : IsOpen {y : Tape | y (e (m,n,w)) = true} :=
    (isOpen_discrete ({true} : Set Bool)).preimage
      (continuous_apply _ : Continuous (fun y : Tape => y (e (m,n,w))))
  refine ⟨_,?_,op.inter (word_open w),hw,hc⟩
  exact fun y h => ⟨w,h.1,h.2⟩

theorem strict : ∃ D : Set Tape, SigmaThree D ∧ ¬ PiThree D := by
  obtain ⟨e,he⟩ := Countable.exists_injective_nat Address
  refine ⟨diagonal e,sigma_diagonal e,?_⟩
  rintro ⟨U,ho,hU⟩
  let x : Tape := fun k => decide (∃ a : Address, e a = k ∧ cylinder a.2.2 ⊆ U a.1 a.2.1)
  have read (m n : ℕ) : x ∈ evalOpen e m n ↔ x ∈ U m n := by
    constructor
    · rintro ⟨w,hw,hc⟩
      obtain ⟨a,ha,hs⟩ := of_decide_eq_true hw
      have ha' := he ha
      subst a
      exact hs hc
    · intro hx
      obtain ⟨w,hw,hs⟩ := subword (ho m n) hx
      exact ⟨w,decide_eq_true ⟨(m,n,w),rfl,hs⟩,hw⟩
  have iff : x ∈ diagonal e ↔ x ∈ (diagonal e)ᶜ := by
    rw [hU]
    exact exists_congr fun m => forall_congr' (read m)
  have hn : x ∉ diagonal e := fun h => iff.mp h h
  exact hn (iff.mpr hn)

theorem pi_pullback {P : Set Tape} (hp : PiThree P) {f : Tape → Tape} (hf : Continuous f) :
    PiThree (f ⁻¹' P) := by
  obtain ⟨U,ho,hU⟩ := hp
  exact ⟨fun m n => f ⁻¹' U m n,fun m n => (ho m n).preimage hf,fun x => hU (f x)⟩

def progression (A : Set ℕ) : Prop :=
  ∃ q : ℕ, 0 < q ∧ ∀ d : ℤ, d ≠ 0 → (q : ℤ) ∣ d → d ∈ D_A A

/-- Even on the image of one fixed padding schedule there is no Π₃ separator
between the positive and negative promises. Zero is explicitly permitted. -/
theorem no_separator (p : ℕ → ℕ) (P : Set Tape)
    (yes : ∀ x, progression (ones (output p x)) → output p x ∈ P)
    (no : ∀ x, D_A (ones (output p x)) ⊆ {0} → output p x ∉ P) : ¬ PiThree P := by
  intro hp
  obtain ⟨D,hD,hnot⟩ := strict
  obtain ⟨f,hf,h⟩ := universal hD p
  have eq : (output p ∘ f) ⁻¹' P = D := by
    ext x
    change output p (f x) ∈ P ↔ x ∈ D
    rw [← (h x).1]
    constructor
    · intro hx
      by_contra hn
      exact no _ (finite_columns hn p) hx
    · rintro ⟨m,hm⟩
      apply yes
      refine ⟨2^m,Nat.pow_pos (by decide),fun d hd hv => ?_⟩
      exact multiples (m := m) hm p hd (by simpa using hv)
  exact hnot (eq ▸ pi_pullback hp ((continuous_output p).comp hf))

theorem no_simple_sufficient (P : Set Tape) (suff : P ⊆ locus)
    (all_steps : ∀ x, progression (ones x) → x ∈ P) : ¬ PiThree P := by
  apply no_separator (fun _ => 0) P (fun _ => all_steps _)
  intro x hx hp
  obtain ⟨_,_,h⟩ := suff hp
  obtain ⟨d,hd,hl,_⟩ := h 1
  have : d = 0 := hx hd
  omega

theorem not_pi_locus : ¬ PiThree locus := by
  apply no_simple_sufficient locus (Set.Subset.refl _)
  rintro x ⟨q,hq,h⟩
  exact gaps_of_multiples hq h

end Erdos332

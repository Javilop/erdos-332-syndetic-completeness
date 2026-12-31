import CountPad

/-! Exact simultaneous gaps. S need not be definable. Even the indexing
family need not be finite. Only the pattern to be translated is finite. -/
namespace Erdos332.Counts
open Set Erdos332.Patch Erdos332.Probe
open scoped Classical
noncomputable section
set_option autoImplicit false

variable {ι α : Type} {c : ℕ → ι} {d : ℕ} {u p q : Vec ι} {z : ℤ}

theorem someRep (c : ℕ → ι) (z : ℤ) : ∃ d p q, Rep c d z p q := by
  let d := 2*z.natAbs
  have h : d < 3^d := Nat.lt_pow_self (n := d) (by decide : 1 < 3)
  exact ⟨d,centered c (by unfold d at *; omega) (by unfold d at *; omega)⟩

def blocked (S : Set (Vec ι)) (c : ℕ → ι) (z : ℤ) (d n : ℕ) :=
  ∃ p q, Rep c d z p q ∧ ∀ t : Vec ι, (∀ i, n ≤ t i) → p+t ∈ S → q+t ∉ S

theorem bad_entry {S : Set (Vec ι)} (h : z ∉ core c S) : ∃ d n, blocked S c z d n := by
  obtain ⟨d,p,q,r⟩ := someRep c z
  have hn : ¬deep S p q := fun hd => h ⟨d,p,q,r,hd⟩
  unfold deep at hn
  push Not at hn
  obtain ⟨n,hn⟩ := hn
  exact ⟨d,n,p,q,r,hn⟩

theorem blocked.raise {S : Set (Vec ι)} {k n m : ℕ} (h : blocked S c z d n)
    (le : d ≤ k) (lb : n ≤ m) : blocked S c z k m := by
  obtain ⟨p,q,r,t⟩ := h
  exact ⟨p,q,r.more le,fun w hw => t w (fun i => lb.trans (hw i))⟩

theorem uniform (S : α → Set (Vec ι)) {T : Set ℤ} (hf : T.Finite)
    (h : ∀ z ∈ T, ∃ i, z ∉ core c (S i)) :
    ∃ d n, ∀ z ∈ T, ∃ i, blocked (S i) c z d n := by
  induction T,hf using Set.Finite.induction_on with
  | empty => exact ⟨0,0,by simp⟩
  | @insert a F _ _ ih =>
    obtain ⟨i,hi⟩ := h a (mem_insert _ _)
    obtain ⟨k,m,ha⟩ := bad_entry hi
    obtain ⟨d,n,hd⟩ := ih (fun z hz => h z (mem_insert_of_mem _ hz))
    refine ⟨d+k,n+m,?_⟩
    intro z hz
    rcases mem_insert_iff.mp hz with rfl|hz
    · exact ⟨i,ha.raise (by omega) (by omega)⟩
    · obtain ⟨j,hj⟩ := hd _ hz
      exact ⟨j,hj.raise (by omega) (by omega)⟩

variable [Fintype ι]

theorem avoid_pattern (hc : rich c) (S : α → Set (Vec ι)) {T : Set ℤ}
    (hf : T.Finite) (h : ∀ z ∈ T, ∃ i, z ∉ core c (S i)) :
    ∃ s : ℤ, ∀ z ∈ T, ∃ i, s+z ∉ ordinary (input c (S i)) := by
  obtain ⟨d,n,hn⟩ := uniform S hf h
  obtain ⟨k,_,s,g⟩ := signs hc d (level ι n) (level ι n)
  refine ⟨s,?_⟩
  intro z hz
  obtain ⟨i,p,q,hp,ht⟩ := hn _ hz
  refine ⟨i,?_⟩
  intro r
  obtain ⟨w,hw,hw'⟩ := (g _ _ _ hp).required r
  rw [add_assoc] at hw hw'
  exact ht (level ι n+w) (fun j => Nat.le_add_right _ _) hw hw'

def width (M : ℕ) (U : Set ℤ) := ∀ z : ℤ, ∃ s ∈ U, z ≤ s ∧ s < z+(M:ℤ)

theorem width_mono {M : ℕ} {U V : Set ℤ} (sub : U ⊆ V) (h : width M U) : width M V := by
  intro z
  obtain ⟨s,hs,e⟩ := h z
  exact ⟨s,sub hs,e⟩

theorem detects (hc : rich c) (S : α → Set (Vec ι)) (M : ℕ)
    (h : width M {z | ∀ i, z ∈ ordinary (input c (S i))}) :
    width M {z | ∀ i, z ∈ core c (S i)} := by
  intro z
  by_contra hn
  have bad (w : ℤ) (hw : w ∈ Ico z (z+(M:ℤ))) : ∃ i, w ∉ core c (S i) := by
    by_contra! h'
    exact hn ⟨w,h',hw⟩
  obtain ⟨s,hs⟩ := avoid_pattern hc S (Set.finite_Ico _ _) bad
  obtain ⟨x,hx,hl,hr⟩ := h (s+z)
  obtain ⟨i,hi⟩ := hs (x-s) (show z ≤ x-s ∧ x-s < z+(M:ℤ) by omega)
  rw [show s+(x-s) = x by omega] at hi
  exact hi (hx i)

theorem exact_window (hc : rich c) (S : α → Set (Vec ι)) (M : ℕ) :
    (width M {z | ∀ i, z ∈ D_A (input c (S i))} ↔
      width M {z | ∀ i, z ∈ core c (S i)}) ∧
    (width M {z | ∀ i, z ∈ ordinary (input c (S i))} ↔
      width M {z | ∀ i, z ∈ core c (S i)}) := by
  have h₁ : {z | ∀ i, z ∈ core c (S i)} ⊆ {z | ∀ i, z ∈ D_A (input c (S i))} :=
    fun _ h i => recurrent _ hc (h i)
  have h₂ : {z | ∀ i, z ∈ D_A (input c (S i))} ⊆ {z | ∀ i, z ∈ ordinary (input c (S i))} :=
    fun _ h i => rec_subset _ (h i)
  exact ⟨⟨fun h => detects hc S M (width_mono h₂ h),width_mono h₁⟩,
    ⟨detects hc S M,width_mono (h₁.trans h₂)⟩⟩

end
end Erdos332.Counts

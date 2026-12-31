import FixUniform

/-! Any sound effective F-sigma test misses a computable set with all
differences recurring. The locations can exceed any given computable floor. -/
namespace Erdos332.Quota.Law.Fixed
open Computable
set_option autoImplicit false

theorem starts_far {x : ℕ → ℕ} (h : ∀ i, after 0 (footprint x i) ≤ x i) :
    StrictMono x := by
  apply strictMono_nat_of_lt_succ
  intro i
  have hh : x i ∈ footprint x (i+1) :=
    (in_footprint ..).mpr ⟨i,Nat.lt_succ_self _,Or.inl rfl⟩
  exact lt_of_lt_of_le (after_gt hh 0) (h (i+1))

theorem locked {x : ℕ → ℕ} (h : StrictMono x) {n i : ℕ} (hn : n < x i) :
    n ∈ harvest x ↔ n ∈ asSet (footprint x i) := by
  refine ⟨?_,fun h' => ⟨i,h'⟩⟩
  intro he
  obtain ⟨j,hj⟩ := (harvest_mem n).mp he
  have hh : j < i := by
    by_contra! hji
    have := h.monotone hji
    omega
  exact (in_footprint ..).mpr ⟨j,hh,hj⟩

theorem diagonal {R : Rule} (hh : safeClosed R) (he : effective R) (hp : atPrefix R)
    {g : ℕ → ℕ} (hg : Computable g) :
    ∃ A : Set ℕ, Computable (tape A) ∧ D_A A = Set.univ ∧ ¬acceptsClosed R A ∧
      ∃ x, A = harvest x ∧ ∀ j, floorAt g j (footprint x j) ≤ x j := by
  obtain ⟨f,hf,hr⟩ := sparse_reject hh he
  let v : Builder := fun p => f p + floorAt g p.1 p.2
  have hv : Computable v := Primrec.nat_add.to_comp.comp hf <|
    Primrec.nat_add.to_comp.comp (Primrec.nat_add.to_comp.comp
      (pafter.to_comp.comp (const 0) snd) fst) (hg.comp fst)
  let x := built v
  have hx (j : ℕ) : x j = f (j,build v j) + floorAt g j (footprint x j) := by
    rw [show footprint x j = build v j from (builds v j).symm]
    rfl
  have hi (j : ℕ) : j ≤ x j := by
    have := hx j
    unfold floorAt at this
    omega
  have hx' : StrictMono x := by
    apply starts_far
    intro j
    have := hx j
    unfold floorAt at this
    omega
  refine ⟨harvest x,computable_harvest hv hi,ladder_full (root_step _) hi,?_,x,rfl,
    fun j => by have := hx j;omega⟩
  rintro ⟨i,hi'⟩
  apply hr i (build v i)
  apply (hp i _ _ _ ?_).mp (hi' _)
  intro n hn
  rw [builds v i]
  exact locked hx' (by have := hx i;omega)

theorem no_effective_version {R : Rule} (he : effective R) (hp : atPrefix R)
    (hs : ∀ A, acceptsClosed R A → erdos_332.answer A) :
    ∃ A : Set ℕ, Computable (tape A) ∧ D_A A = Set.univ ∧
      erdos_332.answer A ∧ ¬acceptsClosed R A := by
  obtain ⟨A,hc,hD,hn,_⟩ := diagonal (fun A h => erdos_332 A (hs A h)) he hp (Computable.const 0)
  have hc' : ComputablePred (fun n => n ∈ A) := ComputablePred.computable_iff.mpr
    ⟨_,hc,funext fun n => propext (tape_reads A n).symm⟩
  refine ⟨A,hc,hD,(sufficient_re hc'.to_re).mpr ?_,hn⟩
  rw [hD]
  exact ⟨1,by decide,fun z => ⟨z,Set.mem_univ _,le_rfl,by omega⟩⟩

end Erdos332.Quota.Law.Fixed

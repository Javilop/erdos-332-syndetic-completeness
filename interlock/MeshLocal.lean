import MeshReach

/-! Every finite stage has positive finite evidence. -/
namespace Erdos332.Interlock
set_option autoImplicit false
open Set

variable {X A B : Set ℕ} {a s C N : ℕ}

theorem Reach.support (h : Reach A C N s) :
    ∃ F ⊆ A, F.Finite ∧ (∀ x ∈ F, N ≤ x) ∧ Reach F C N s := by
  induction h with
  | start => exact ⟨∅,empty_subset _,finite_empty,by simp,.start⟩
  | push _ k ih =>
    obtain ⟨E,sub,fe,l,r⟩ := ih
    obtain ⟨X,Y,fx,fy,sx,sy,m,n,w⟩ := k
    refine ⟨E ∪ (X ∪ Y),union_subset sub (union_subset sx sy),fe.union (fx.union fy),
      ?_,.push (r.restrict subset_union_left le_rfl) ?_⟩
    · rintro x (hx | hx | hx)
      · exact l _ hx
      · exact m _ hx
      · exact n _ hx
    · exact ⟨X,Y,fx,fy,fun _ e => Or.inr (Or.inl e),fun _ e => Or.inr (Or.inr e),m,n,w⟩

theorem Grow.keep (h : Grow A C) (k : ℕ) (sub : ∀ x ∈ A, k ≤ x → x ∈ B) :
    Grow B C := by
  intro n
  obtain ⟨s,hs,r⟩ := h (n+k)
  obtain ⟨F,z,_,l,w⟩ := r.support
  have t : F ⊆ B := by
    intro x hx
    have := l x hx
    exact sub x (z hx) (by omega)
  exact ⟨s,by omega,w.restrict t (by omega)⟩

theorem bits_open (h : X.Finite) : IsOpen {p : Tape | X ⊆ ones p} := by
  induction X, h using Set.Finite.induction_on with
  | empty => simp [isOpen_univ]
  | @insert x Y _ _ ih =>
    have eq : {p : Tape | insert x Y ⊆ ones p} =
        {p : Tape | p x=true} ∩ {p | Y ⊆ ones p} := by
      ext p
      simp [Set.insert_subset_iff,ones]
    rw [eq]
    exact ((isOpen_discrete ({true} : Set Bool)).preimage
      (continuous_apply x : Continuous (fun p : Tape => p x))).inter ih

theorem stage_open (C n : ℕ) :
    IsOpen {p : Tape | ∃ s ≥ n, Reach (ones p) C n s} := by
  rw [isOpen_iff_forall_mem_open]
  rintro p ⟨s,hs,h⟩
  obtain ⟨F,t,f,_,k⟩ := h.support
  exact ⟨_,fun _ e => ⟨s,hs,k.restrict e le_rfl⟩,bits_open f,t⟩

theorem gdelta (C : ℕ) : ∃ U : ℕ → Set Tape, (∀ n, IsOpen (U n)) ∧
    {p : Tape | Grow (ones p) C} = ⋂ n, U n := by
  refine ⟨fun n => {p | ∃ s ≥ n, Reach (ones p) C n s},stage_open C,?_⟩
  ext p
  simp only [Grow,mem_iInter,mem_ofPred_eq]

end Erdos332.Interlock

import OvEnvelope
import OvSplice

/-! Diagonal construction and the classification of tail-invariant G-delta sufficient tests. -/
namespace Erdos332.Reach
open Set
noncomputable section
open scoped Classical
set_option autoImplicit false

theorem fuse {S : Set ℤ} {U : ℕ → Set Tape} {c : ℕ → Part}
    (hs : ∀ n, step S (U n) n (c n) (c (n+1))) :
    ∃ x ∈ ⋂ n, U n, spectrum x ⊆ S := by
  have sm : StrictMono (fun n => (c n).1) := strictMono_nat_of_lt_succ fun i => (hs i).1
  have sl : ∀ i, i ≤ (c i).1 := fun i => sm.id_le i
  have tail : ∀ i j, i ≤ j → agree (c i).1 (c i).2 (c j).2 := by
    intro i j hij
    induction j, hij using Nat.le_induction with
    | base => exact fun _ _ => rfl
    | succ j h ih =>
      intro d hd
      exact (ih d hd).trans ((hs j).2.1 d (hd.trans_le (sm.monotone h)))
  let x : Tape := fun n => (c (n+1)).2 n
  have ag : ∀ i, agree (c i).1 (c i).2 x := by
    intro i d hd
    rcases le_total i (d+1) with hi|hi
    · exact tail _ _ hi _ hd
    · exact (tail _ _ hi d (sl (d+1))).symm
  refine ⟨x,mem_iInter.mpr (fun n => (hs n).2.2.1 _ (ag (n+1))),?_⟩
  intro d hd
  obtain ⟨a,b,ha,hb,h₁,h₂,he⟩ := (mem_iff _ _).mp hd (c d.natAbs).1
  have hit : ∃ n : ℕ, max a b < (c (n+1)).1 := ⟨max a b,sl (max a b+1)⟩
  let n := Nat.find hit
  have hi : max a b < (c (n+1)).1 := Nat.find_spec hit
  have hn : d.natAbs ≤ n := by
    by_contra! h
    have hh : (c (n+1)).1 ≤ (c d.natAbs).1 := sm.monotone h
    omega
  have lo : (c n).1 ≤ max a b := by
    by_cases hz : n=0
    · have h' : (c n).1 ≤ (c d.natAbs).1 := sm.monotone (by omega)
      omega
    · have hh : ¬ max a b < (c (n-1+1)).1 := Nat.find_min hit (by change n-1 < n;omega)
      rw [Nat.sub_add_cancel (by omega)] at hh
      omega
  have hx : a ∈ ones (c (n+1)).2 := (ag (n+1) a (by omega)).trans ha
  have hy : b ∈ ones (c (n+1)).2 := (ag (n+1) b (by omega)).trans hb
  rw [← he]
  exact (hs n).2.2.2 a b hx hy (by omega) (by rwa [he])

theorem classification (F : Set Tape) :
    (∃ P : Set Tape, F ⊆ P ∧ stable P ∧ simple P ∧ P ⊆ locus) ↔ possible F := by
  refine ⟨?_,sufficient⟩
  rintro ⟨P,hF,hs,⟨U,hu,he⟩,hp⟩ S hc
  obtain ⟨c,hc⟩ := chain hF hs hu he hc
  obtain ⟨x,hx,ht⟩ := fuse hc
  rw [← he] at hx
  exact mono_gaps ht (hp hx)

end
end Erdos332.Reach

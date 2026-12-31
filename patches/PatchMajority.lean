import PatchRamsey

/-! How many hits force a uniform bound? Distinguish an individual
bound from a single bound valid for the entire class of inputs. -/
namespace Erdos332.Patch
open Set
open scoped Classical
noncomputable section
set_option autoImplicit false

theorem many_handles (d r : ℕ) :
    ∃ n ≥ d, ∃ U ⊆ fan d n, U.ncard = r := by
  induction r with
  | zero => exact ⟨d,le_rfl,∅,empty_subset _,ncard_empty _⟩
  | succ r ih =>
    obtain ⟨n,hn,U,hu,hc⟩ := ih
    have nh : 3^n ∉ U := fun h => by have := shortFan (hu h); omega
    refine ⟨n+1,by omega,insert (3^n) U,?_,?_⟩
    · rintro a (rfl|ha)
      · exact ⟨0,startFan _ _,Or.inr ⟨hn,by simp⟩⟩
      exact ⟨_,hu ha,Or.inl rfl⟩
    rw [ncard_insert_of_notMem nh ((fan_finite _ _).subset hu),hc]

theorem many_pairs {q d a b : ℕ} (hq : q ≤ d) (ha : a ∈ fan q d)
    (hb : b ∈ fan q d) (hne : a ≠ b) (r : ℕ) :
    ∃ n, ∃ U : Set ℕ, U.Finite ∧ U.ncard = r ∧ shift a U ∪ shift b U ⊆ fan q n ∧
      (shift a U ∪ shift b U).ncard = 2*r := by
  obtain ⟨n,hn,U,hu,hc⟩ := many_handles d r
  have hf := (fan_finite _ _).subset hu
  have sub : ∀ c ∈ fan q d, shift c U ⊆ fan q n := by
    rintro c hh _ ⟨x,hx,rfl⟩
    exact (splitFan hn _).mpr ⟨x,by rw [max_eq_right hq]; exact hu hx,c,hh,Nat.add_comm _ _⟩
  have dis : Disjoint (shift a U) (shift b U) := by
    apply disjoint_left.mpr
    rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,he⟩
    change b + y = a + x at he
    have ha' := shortFan ha
    have hb' := shortFan hb
    have eq (u v : ℕ) (h : u < 3^d) (hv : v ∈ U) :
        (u+v) % 3^d = u := by
      obtain ⟨j,rfl⟩ := divFan (hu hv)
      rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt h]
    exact hne ((eq a x (by omega) hx).symm.trans ((congrArg (· % 3^d) he.symm).trans
      (eq b y (by omega) hy)))
  refine ⟨n,U,hf,hc,union_subset (sub _ ha) (sub _ hb),?_⟩
  rw [ncard_union_eq dis (hf.image _) (hf.image _),shift_size,shift_size,hc,two_mul]

theorem pair_overlap {U A F : Set ℕ} {a b t : ℕ} (hf : U.Finite)
    (hs : F ⊆ shift a U ∪ shift b U) (h : U.ncard < (hits A F t).ncard) :
    ∃ x ∈ U, t+(a+x) ∈ A ∧ t+(b+x) ∈ A := by
  let V := {x | x ∈ U ∧ t+(a+x) ∈ A}
  let W := {x | x ∈ U ∧ t+(b+x) ∈ A}
  have sv : V ⊆ U := fun _ hx => hx.1
  have sw : W ⊆ U := fun _ hx => hx.1
  have hv := hf.subset sv
  have hw := hf.subset sw
  have hh : hits A F t ⊆ shift a V ∪ shift b W := by
    rintro x ⟨hx,hy⟩
    rcases hs hx with ⟨u,hu,rfl⟩|⟨u,hu,rfl⟩
    · exact Or.inl ⟨u,⟨hu,hy⟩,rfl⟩
    exact Or.inr ⟨u,⟨hu,hy⟩,rfl⟩
  by_contra hb
  have dis : Disjoint V W :=
    disjoint_left.mpr fun x hx hy => hb ⟨x,hx.1,hx.2,hy.2⟩
  have hc := (ncard_le_ncard hh ((hv.image _).union (hw.image _))).trans (ncard_union_le _ _)
  rw [shift_size,shift_size,← ncard_union_eq dis hv hw] at hc
  exact h.not_ge (hc.trans (ncard_le_ncard (union_subset sv sw) hf))

theorem majority {A : Set ℕ} {q H J : ℕ} (h : lateSamples A q H J)
    (hj : (H+1)/2 < J) (z : ℤ) (hz : (3:ℤ)^q ∣ z) (hne : z ≠ 0) : z ∈ D_A A := by
  let d := q+2*z.natAbs
  have hu : (d:ℤ) < (3:ℤ)^d := by exact_mod_cast (Nat.lt_pow_self (n := d) (by decide : 1 < 3))
  obtain ⟨a,ha,b,hb,hab⟩ := realize (n := d) (by unfold d; omega : q ≤ d) z hz
    (by unfold d at *; omega) (by unfold d at *; omega)
  obtain ⟨n,U,hf,hc,hs,he⟩ := many_pairs (by unfold d; omega : q ≤ d) ha hb
    (by omega) ((H+1)/2)
  obtain ⟨W,hw,hh⟩ := exists_subset_card_eq
    (show H ≤ (shift a U ∪ shift b U).ncard by omega)
  apply (mem_iff _ _).mpr
  intro N
  obtain ⟨t,ht,ht'⟩ := h n W (hw.trans hs) hh N
  obtain ⟨x,_,hx,hy⟩ := pair_overlap (t := t) (A := A) hf hw (by omega)
  exact ⟨_,_,hx,hy,by omega,by omega,by omega⟩

end
end Erdos332.Patch

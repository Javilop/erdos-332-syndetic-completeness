import CountLattice

/-! A complete aligned block around any multiple of a power of three
has all the low signatures, translated by a common vector. -/
namespace Erdos332.Counts
open Set Erdos332.Patch Erdos332.Probe
open scoped Classical
noncomputable section
set_option autoImplicit false

variable {ι α : Type} {c : ℕ → ι} {d k a b : ℕ}

theorem top (c : ℕ → ι) (h : d ≤ k) (ha : a ∈ fan d k) (hb : b ∈ fan d k) :
    ∃ u v, ∀ z p q, Rep c d z p q → Rep c k ((a:ℤ)-b+z) (p+u) (q+v) := by
  induction k,h using Nat.le_induction generalizing a b with
  | base =>
    rw [noFan le_rfl ha,noFan le_rfl hb]
    exact ⟨0,0,by simp⟩
  | succ k _ ih =>
    obtain ⟨x,hx,f⟩ := ha
    obtain ⟨y,hy,g⟩ := hb
    obtain ⟨u,v,G⟩ := ih hx hy
    rcases f with f|⟨_,f⟩ <;> rcases g with g|⟨_,g⟩ <;> subst a <;> subst b
    · exact ⟨u,v,fun z p q h => (G z p q h).keep⟩
    · refine ⟨u,v+unitAt (c k),?_⟩
      intro z p q h
      rw [show (x:ℤ)-↑(3^k+y:ℕ)+z = ((x:ℤ)-y+z)-↑(3^k:ℕ) by omega,← add_assoc q]
      exact (G z p q h).minus
    · refine ⟨u+unitAt (c k),v,?_⟩
      intro z p q h
      rw [show (↑(3^k+x:ℕ):ℤ)-y+z = ↑(3^k:ℕ)+((x:ℤ)-y+z) by omega,← add_assoc p]
      exact (G z p q h).plus
    · refine ⟨u,v,?_⟩
      intro z p q h
      rw [show (↑(3^k+x:ℕ):ℤ)-↑(3^k+y:ℕ) = (x:ℤ)-y by omega]
      exact (G z p q h).keep

theorem top_multiple (c : ℕ → ι) (d : ℕ) (s : ℤ) (hm : (3:ℤ)^d ∣ s) :
    ∃ k u v, ∀ z p q, Rep c d z p q → Rep c k (s+z) (p+u) (q+v) := by
  let k := 2*s.natAbs+d
  have h : (k:ℤ) < (3:ℤ)^k := by
    exact_mod_cast Nat.lt_pow_self (n := k) (by decide : 1 < 3)
  have hk : d ≤ k := by unfold k; omega
  obtain ⟨x,hx,y,hy,e⟩ := Erdos332.Patch.realize hk s hm
    (by unfold k at *; omega) (by unfold k at *; omega)
  rw [← e]
  exact ⟨k,top c hk hx hy⟩

variable [Fintype ι]

theorem low_block (hc : rich c) {T : Set (Grid ι)} (ht : T.Finite) :
    ∃ d, ∀ x ∈ T, ∃ z p q, Rep c d z p q ∧ delta p q=x := by
  induction T,ht using Set.Finite.induction_on with
  | empty => exact ⟨0,by simp⟩
  | @insert a F _ _ ih =>
    obtain ⟨d,h⟩ := ih
    obtain ⟨k,s,u,v,e,g⟩ := high_any hc 0 a
    refine ⟨d+k,?_⟩
    intro x hx
    rcases mem_insert_iff.mp hx with rfl|hx
    · have h' := g _ _ _ .empty
      simp only [zero_add,add_zero] at h'
      exact ⟨s,u,v,h'.more (by omega),e⟩
    · obtain ⟨z,p,q,r,e'⟩ := h x hx
      exact ⟨z,p,q,r.more (by omega),e'⟩

end
end Erdos332.Counts

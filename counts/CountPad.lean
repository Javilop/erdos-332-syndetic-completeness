import CountForce

/-! Two uses of high digits. Common ones realize a difference.
Disjoint ones of opposite signs destroy a whole bad interval at once. -/
namespace Erdos332.Counts
open Set Erdos332.Patch Erdos332.Probe
open scoped Classical
noncomputable section
set_option autoImplicit false

variable {ι : Type} {c : ℕ → ι} {d a : ℕ} {u p q : Vec ι} {z : ℤ}

theorem count_le (h : word c d a u) (i : ι) : u i ≤ a := by
  induction d generalizing a u with
  | zero => simp [word] at h; simp [h]
  | succ k ih =>
    obtain ⟨x,v,h,(⟨e,f⟩|⟨e,f⟩)⟩ := h
    · rw [e,f]; exact ih h
    · rw [e,f,Pi.add_apply,unitAt]
      have := ih h
      have := Nat.pow_pos (n := k) (by decide : 0 < 3)
      split <;> omega

variable [Fintype ι]

theorem fill (hc : rich c) (d : ℕ) (v : Vec ι) :
    ∃ k ≥ d, ∃ y : ℕ, ∀ x w, word c d x w → word c k (y+x) (w+v) := by
  induction v using vec_ind with
  | z0 => exact ⟨d,le_rfl,0,by simp⟩
  | inc t i ih =>
    obtain ⟨k,hk,y,hy⟩ := ih
    obtain ⟨j,hj,e⟩ := hc i k
    refine ⟨j+1,by omega,3^j+y,?_⟩
    intro x w h
    exact ⟨y+x,w+t,widen (hy x w h) hj,Or.inr ⟨by omega, by rw [e,add_assoc]⟩⟩

theorem signs (hc : rich c) (d : ℕ) (v w : Vec ι) :
    ∃ k ≥ d, ∃ s : ℤ, ∀ z p q, Rep c d z p q → Rep c k (s+z) (p+v) (q+w) := by
  have pos (v : Vec ι) :
      ∃ k ≥ d, ∃ s : ℤ, ∀ z p q, Rep c d z p q → Rep c k (s+z) (p+v) q := by
    induction v using vec_ind with
    | z0 => exact ⟨d,le_rfl,0,by simp⟩
    | inc t i ih =>
      obtain ⟨k,hk,s,hs⟩ := ih
      obtain ⟨j,hj,e⟩ := hc i k
      refine ⟨j+1,by omega,↑(3^j:ℕ)+s,?_⟩
      intro z p q h
      have h' := ((hs z p q h).more hj).plus
      rw [e,add_assoc] at h'
      rwa [add_assoc]
  induction w using vec_ind with
  | z0 => simpa only [add_zero] using pos v
  | inc t i ih =>
    obtain ⟨k,hk,s,hs⟩ := ih
    obtain ⟨j,hj,e⟩ := hc i k
    refine ⟨j+1,by omega,s-↑(3^j:ℕ),?_⟩
    intro z p q h
    have h' := ((hs z p q h).more hj).minus
    rw [e,show s+z-↑(3^j:ℕ)=s-↑(3^j:ℕ)+z by omega,add_assoc q] at h'
    exact h'

variable (S : Set (Vec ι))

def deep (P Q : Vec ι) := ∀ n : ℕ, ∃ t : Vec ι, (∀ i, n ≤ t i) ∧ P+t ∈ S ∧ Q+t ∈ S

def core (c : ℕ → ι) (S : Set (Vec ι)) : Set ℤ :=
  {z | ∃ d p q, Rep c d z p q ∧ deep S p q}

theorem recurrent (hc : rich c) : core c S ⊆ D_A (input c S) := by
  rintro z ⟨d,p,q,h,hd⟩
  apply (mem_iff _ _).mpr
  intro N
  obtain ⟨x,y,hx,hy,e⟩ := h.realizePair
  obtain ⟨t,ht,hp,hq⟩ := hd N
  obtain ⟨k,_,b,hb⟩ := fill hc d t
  have h1 := hb _ _ hx
  have h2 := hb _ _ hy
  refine ⟨b+x,b+y,⟨k,p+t,h1,hp⟩,⟨k,q+t,h2,hq⟩,?_,?_,by omega⟩
  · have hm := count_le h1 (c 0)
    rw [Pi.add_apply] at hm
    exact (ht (c 0)).trans (by omega)
  · have hm := count_le h2 (c 0)
    rw [Pi.add_apply] at hm
    exact (ht (c 0)).trans (by omega)

end
end Erdos332.Counts

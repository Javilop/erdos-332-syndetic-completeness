import MeshCopy

/-! A one-list specialization. In particular every lattice is admitted
with its exact spacing and a common initial segment is immaterial. -/
namespace Erdos332.Interlock
set_option autoImplicit false
open Set
variable {X A : Set ℕ} {a b C : ℕ}

def Single (X : Set ℕ) (C : ℕ) : Prop :=
  ∀ a b, Part X a b → Out X a b → NextTo X a b (b-a+C)

theorem NextTo.larger {s t : ℕ} (h : NextTo X a b s) (le : s ≤ t) :
    NextTo X a b t := by
  obtain ⟨x,hx,w⟩ := h
  exact ⟨x,hx,by omega⟩

theorem Single.mesh (h : Single X C) : Mesh X X C := by
  intro i j k l x y has
  by_cases t : j-i ≤ l-k
  · by_cases s : Out X i j
    · exact Or.inl ((h i j x s).larger (by omega))
    have := has.resolve_left s
    have q : i ≤ k ∧ l ≤ j := by
      by_contra! w
      by_cases e : k < i
      · exact s ⟨k,y.1,Or.inl e⟩
      exact s ⟨l,y.2.1,Or.inr (by omega)⟩
    exact Or.inr ((h k l y this).larger (by omega))
  · have s : Out X k l := by
      by_cases e : i < k
      · exact ⟨i,x.1,Or.inl e⟩
      exact ⟨j,x.2.1,Or.inr (by omega)⟩
    exact Or.inr ((h k l y s).larger (by omega))

theorem one_list (h : ∀ n : ℕ, ∃ E ⊆ A, E.Finite ∧ (∀ x ∈ E, n ≤ x) ∧
    Single E C ∧ ∃ x ∈ E, ∃ y ∈ E, y+n ≤ x) : Anchored A C := by
  intro n
  obtain ⟨E,s,f,k,h,x,hx,y,hy,le⟩ := h n
  exact ⟨E,E,f,f,s,s,k,k,⟨x,hx,hx⟩,⟨x,hx,y,hy,le⟩,h.mesh⟩

def grid (C n : ℕ) := (fun k : ℕ => k*C) '' Icc n (n+n)

def lattice (C : ℕ) : Set ℕ := {x | ∃ k : ℕ, k*C=x}

theorem grid_single (hc : 0 < C) (n : ℕ) : Single (grid C n) C := by
  rintro a b ⟨⟨i,⟨li,ri⟩,rfl⟩,⟨j,⟨lj,rj⟩,rfl⟩,_⟩ ⟨_,⟨k,⟨lk,rk⟩,rfl⟩,w⟩
  dsimp only at *
  rcases w with h | h
  · have lt := lt_of_mul_lt_mul_right h (Nat.zero_le _)
    have eq : (i-1)*C+C=i*C := by
      rw [← Nat.succ_mul,show (i-1).succ=i by omega]
    exact ⟨(i-1)*C,⟨i-1,⟨by omega,by omega⟩,rfl⟩,Or.inl ⟨by omega,by omega⟩⟩
  · have lt := lt_of_mul_lt_mul_right h (Nat.zero_le _)
    have eq : (j+1)*C=j*C+C := Nat.succ_mul j C
    exact ⟨(j+1)*C,⟨j+1,⟨by omega,by omega⟩,rfl⟩,Or.inr ⟨by omega,by omega⟩⟩

theorem lattice_pass (hc : 0 < C) : Anchored (lattice C) C := by
  apply one_list
  intro n
  refine ⟨grid C n,?_,(finite_Icc _ _).image _,?_,grid_single hc n,
    ⟨(n+n)*C,⟨n+n,⟨by omega,le_rfl⟩,rfl⟩,n*C,⟨n,⟨le_rfl,by omega⟩,rfl⟩,?_⟩⟩
  · rintro _ ⟨k,_,rfl⟩
    exact ⟨k,rfl⟩
  · rintro _ ⟨k,hk,rfl⟩
    exact hk.1.trans (Nat.le_mul_of_pos_right _ hc)
  · rw [Nat.add_mul]
    exact Nat.add_le_add_left (Nat.le_mul_of_pos_right n hc) _

theorem lattice_exact (hc : 0 < C) (w : ℕ) : Width (lattice C) w ↔ C ≤ w := by
  have sp : Spaced (lattice C) C := by
    rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩ lt
    have less := lt_of_mul_lt_mul_right lt (Nat.zero_le _)
    rw [← Nat.succ_mul]
    exact Nat.mul_le_mul_right _ less
  refine ⟨sp.lower,fun le z => ?_⟩
  obtain ⟨d,hd,l,r⟩ := (lattice_pass hc).grow.width hc z
  exact ⟨d,hd,l,by omega⟩

theorem threes : Test (lattice 3) ∧ Width (lattice 3) 3 ∧ ¬ Width (lattice 3) 2 :=
  ⟨⟨3,by decide,(lattice_pass (by decide)).grow⟩,
    (lattice_exact (by decide) 3).mpr le_rfl,
    fun h => (by decide : ¬3 ≤ 2) ((lattice_exact (by decide) 2).mp h)⟩

end Erdos332.Interlock

import SplitDefs

/-! # Six consecutive integers suffice

Writing a number as x(i)+2x(j) separates its bits. At an increment at
least one of the two indices increases by exactly one. This matters when
a six-point window starts one past a multiple of four.
-/
namespace Erdos332.Split
open Set

theorem increment (n : ℕ) :
    ∃ i j u v, n = x i + 2*x j ∧ n+1 = x u + 2*x v ∧ (u=i+1 ∨ v=j+1) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hz : n = 0
    · subst n
      refine ⟨0,0,2*0+1,0,?_,?_,Or.inl rfl⟩
      · simp [zero]
      · rw [odd,zero]
    obtain ⟨i,j,u,v,a,b,h⟩ := ih (n/2) (by omega)
    by_cases h0 : n%2 = 0
    · refine ⟨2*j,i,2*j+1,i,?_,?_,Or.inl rfl⟩
      · rw [even]; omega
      · rw [odd]; omega
    · refine ⟨2*j+1,i,2*v,u,?_,?_,?_⟩
      · rw [odd]; omega
      · rw [even]; omega
      · omega

/-- Prefixes may be required far to the right, with both endpoints large. -/
theorem late {A : Set ℕ} (h : Hits A) (L N : ℕ) :
    ∃ t : ℕ, N ≤ t ∧ ∀ i ≤ L,
      (t+x i ∈ A ∨ t+x (i+1) ∈ A) ∧
      ∃ b ∈ A, N ≤ b ∧ (b+2*x i=t ∨ b+2*x (i+1)=t) := by
  let R := N + L + 2*x (L+1)
  obtain ⟨t,ht⟩ := h (R+2)
  obtain ⟨b,_,hb⟩ := (ht R le_rfl).2
  have g := grows R
  have g' := grows (R+1)
  have th : R ≤ t := by omega
  have mono : ∀ i ≤ L+1, x i ≤ x (L+1) := by
    have step : ∀ n : ℕ, x n < x (n+1) := by
      intro n
      induction n using Nat.strong_induction_on with
      | ind n ih =>
        rw [split n,split (n+1)]
        by_cases he : (n+1)/2=n/2
        · rw [he]; omega
        · have e : (n+1)/2=n/2+1 := by omega
          rw [e]
          have := ih (n/2) (by omega)
          omega
    intro i hi
    exact (strictMono_nat_of_lt_succ step).monotone hi
  refine ⟨t,by unfold R at *; omega,?_⟩
  intro i hi
  obtain ⟨a,b,hb,hb'⟩ := ht i (by unfold R; omega)
  have := mono i (by omega)
  have := mono (i+1) (by omega)
  exact ⟨a,b,hb,by unfold R at th; omega,hb'⟩

theorem single {A : Set ℕ} (h : Hits A) (q N : ℕ) :
    window A 4 N (4*(q : ℤ)) := by
  obtain ⟨i,j,_,_,e,_,_⟩ := increment q
  obtain ⟨t,nt,ht⟩ := late h (2*i+2*j) N
  have a := (ht (2*i) (by omega)).1
  obtain ⟨b,hb,nb,b0⟩ := (ht (2*j) (by omega)).2
  rw [even,odd] at a b0
  rcases a with a | a
  · exact ⟨_,b,a,hb,by omega,nb,by omega,by omega⟩
  · exact ⟨_,b,a,hb,by omega,nb,by omega,by omega⟩

theorem bridge {A : Set ℕ} (h : Hits A) (q N : ℕ) :
    window A 6 N (4*(q : ℤ)+1) := by
  obtain ⟨i,j,u,v,e,f,hinc⟩ := increment q
  obtain ⟨t,nt,ht⟩ := late h (2*(i+j+u+v)+2) N
  rcases hinc with hi|hj
  · subst u
    have a := (ht (2*i+1) (by omega)).1
    rw [show 2*i+1+1=2*(i+1) by omega,odd,even] at a
    rcases a with a|a
    · obtain ⟨b,hb,nb,b0⟩ := (ht (2*j) (by omega)).2
      rw [even,odd] at b0
      exact ⟨_,b,a,hb,by omega,nb,by omega,by omega⟩
    · obtain ⟨b,hb,nb,b0⟩ := (ht (2*v) (by omega)).2
      rw [even,odd] at b0
      exact ⟨_,b,a,hb,by omega,nb,by omega,by omega⟩
  · subst v
    obtain ⟨b,hb,nb,b0⟩ := (ht (2*j+1) (by omega)).2
    rw [show 2*j+1+1=2*(j+1) by omega,odd,even] at b0
    rcases b0 with b0|b0
    · have a := (ht (2*i) (by omega)).1
      rw [even,odd] at a
      rcases a with a|a <;> exact ⟨_,b,a,hb,by omega,nb,by omega,by omega⟩
    · have a := (ht (2*u) (by omega)).1
      rw [even,odd] at a
      rcases a with a|a <;> exact ⟨_,b,a,hb,by omega,nb,by omega,by omega⟩

theorem positive {A : Set ℕ} (h : Hits A) (N : ℕ) {z : ℤ} (hz : 0 ≤ z) :
    window A 6 N z := by
  let q := z.toNat / 4
  by_cases h0 : z%4 = 0
  · obtain ⟨a,b,ha,hb,na,nb,l,r⟩ := single h q N
    exact ⟨a,b,ha,hb,na,nb,by unfold q at *; omega,by unfold q at *; omega⟩
  by_cases h1 : z%4 = 1
  · have eq : z = 4*(q : ℤ)+1 := by unfold q; omega
    rw [eq]; exact bridge h q N
  obtain ⟨a,b,ha,hb,na,nb,l,r⟩ := single h (q+1) N
  exact ⟨a,b,ha,hb,na,nb,by unfold q at *; omega,by unfold q at *; omega⟩

theorem signed {A : Set ℕ} (h : Hits A) (N : ℕ) (z : ℤ) :
    window A 6 N z := by
  by_cases hz : 0 ≤ z
  · exact positive h N hz
  by_cases hl : 0 ≤ -z-5
  · obtain ⟨a,b,ha,hb,na,nb,l,r⟩ := positive h N hl
    exact ⟨b,a,hb,ha,nb,na,by omega,by omega⟩
  obtain ⟨a,_,ha,_,na,_,_,_⟩ := single h 0 N
  exact ⟨a,a,ha,ha,na,na,by omega,by omega⟩

theorem upper {A : Set ℕ} (h : Hits A) : Width A 6 := by
  intro z
  by_contra hn
  have small : ∀ d ∈ Ico z (z+(6:ℤ)), (witnesses A d).Finite := by
    intro d hd
    by_contra hi
    exact hn ⟨d,hi,hd.1,by simpa using hd.2⟩
  obtain ⟨B,hB⟩ := (((finite_Ico z (z+(6:ℤ))).biUnion small).image Prod.fst).bddAbove
  obtain ⟨a,b,ha,hb,ha',_,hl,hu⟩ := signed h (B+1) z
  have bound : a ≤ B := by
    apply hB
    exact ⟨(a,b), mem_biUnion ⟨hl,by simpa using hu⟩ ⟨ha,hb,rfl⟩, rfl⟩
  omega

theorem sufficient (A : Set ℕ) : Hits A → HasBoundedGaps (D_A A) :=
  fun h => ⟨6, by omega, upper h⟩

#print axioms increment
#print axioms late
#print axioms single
#print axioms bridge
#print axioms positive
#print axioms signed
#print axioms upper
#print axioms sufficient

end Erdos332.Split

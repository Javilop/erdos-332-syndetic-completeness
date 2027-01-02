import ReturnCuts

/-! Spectral support for two separated channels. These results are used
only for the obstruction and the negative direction of the delay law. -/
namespace Erdos332.Returns
open Interlock Set Filter
set_option autoImplicit false

def Across (S T : Set ℕ) (d : ℤ) : Prop :=
  ∀ N : ℕ, ∃ p ∈ S, ∃ t ∈ T, N ≤ p ∧ N ≤ t ∧ (t:ℤ) - p = d

def Inside (S : Set ℕ) (k : ℕ) : Set ℕ :=
  {z | ∃ p ∈ S, z = p+k}

variable {S T U V : Set ℕ} {d : ℤ} {h k r : ℕ}

theorem Across.flip (x : Across S T d) : Across T S (-d) := by
  intro N
  obtain ⟨p,hp,t,ht,a,b,c⟩ := x N
  exact ⟨t,ht,p,hp,b,a,by omega⟩

theorem Across.left (x : Across (S ∪ T) U d) : Across S U d ∨ Across T U d := by
  by_contra! no
  unfold Across at no
  push Not at no
  obtain ⟨⟨N,hN⟩,M,hM⟩ := no
  obtain ⟨p,hp,t,ht,a,b,c⟩ := x (N+M)
  rcases hp with hs | ht'
  · exact hN p hs t ht (by omega) (by omega) c
  · exact hM p ht' t ht (by omega) (by omega) c

theorem Across.right (x : Across S (T ∪ U) d) : Across S T d ∨ Across S U d := by
  have g := x.flip.left.imp Across.flip Across.flip
  rwa [neg_neg] at g

theorem Across.zero (x : Across S S d) (s : Far S) : d = 0 := by
  obtain ⟨N,l⟩ := s (d.natAbs)
  obtain ⟨p,hp,t,ht,a,b,c⟩ := x N
  rcases lt_trichotomy p t with w|w|w
  · have := l p hp t ht a w
    omega
  · omega
  · have := l t ht p hp b w
    omega

theorem Across.inside (x : Across (Inside S k) T d) : Across S T (d+k) := by
  intro N
  obtain ⟨u,⟨p,hp,e⟩,t,ht,a,b,c⟩ := x (N+k)
  exact ⟨p,hp,t,ht,by omega,by omega,by omega⟩

theorem overlay_union (S T : Set ℕ) (h : ℕ) : Overlay S T h = (S ∪ Inside S h) ∪ T := by
  ext n; simp only [Overlay,Inside,mem_ofPred_eq,mem_union]
  constructor
  · rintro (⟨p,hp,e|e⟩ | u)
    · exact Or.inl (Or.inl (e.symm ▸ hp))
    · exact Or.inl (Or.inr ⟨p,hp,e⟩)
    · exact Or.inr u
  · rintro ((u|⟨p,hp,e⟩)|v)
    · exact Or.inl ⟨n,u,Or.inl rfl⟩
    · exact Or.inl ⟨p,hp,Or.inr e⟩
    · exact Or.inr v

theorem pair_only (s : Far S) (x : Across (S ∪ Inside S h) (S ∪ Inside S h) d) :
    d = 0 ∨ d = h ∨ d = -(h:ℤ) := by
  rcases x.left with j|j
  · rcases j.right with a|a
    · exact Or.inl (a.zero s)
    · have := a.flip.inside.zero s
      omega
  · rcases j.right with a|a
    · have := a.inside.zero s
      omega
    · have := a.inside.flip.inside.zero s
      omega

theorem support (s : Far S) (t : Far T) (x : d ∈ D_A (Overlay S T h)) :
    d = 0 ∨ d = h ∨ d = -(h:ℤ) ∨ Across S T d ∨ Across S T (d+h) ∨
    Across S T (-d) ∨ Across S T (-d+h) := by
  rw [overlay_union,mem_iff] at x
  have w : Across ((S ∪ Inside S h) ∪ T) ((S ∪ Inside S h) ∪ T) d := by
    intro N
    obtain ⟨a,b,u,v,l,g,c⟩ := x N
    exact ⟨b,v,a,u,g,l,c⟩
  rcases w.left with j|j
  · rcases j.right with a|a
    · rcases pair_only s a with e|e|e <;> simp only [e,true_or,or_true]
    · rcases a.left with b|b
      · exact Or.inr (Or.inr (Or.inr (Or.inl b)))
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl b.inside))))
  · rcases j.right with a|a
    · rcases a.flip.left with b|b
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl b)))))
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr b.inside)))))
    exact Or.inl (a.zero t)

theorem no_cross (s : Far S) (t : Far T) (f : ∀ d, ¬Across S T d) (h : ℕ) :
    ¬ HasBoundedGaps (D_A (Overlay S T h)) := by
  rintro ⟨w,_,b⟩
  obtain ⟨d,x,g,_⟩ := b ((h:ℤ)+1)
  rcases support s t x with r|r|r|r|r|r|r <;> first | omega | exact f _ r

theorem isolated (s : Far S) (t : Far T) : ¬ Test (Overlay S T 0) := by
  intro g
  obtain ⟨r,k⟩ := (cuts s t g).exists
  obtain ⟨p,_,u,_,_,_,z⟩ := k 0
  omega

end Erdos332.Returns

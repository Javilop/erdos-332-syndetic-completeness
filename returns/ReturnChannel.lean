import ReturnThin

/-! A structural classification of the original two-list rule on the
union of a delayed channel and a single channel. -/
namespace Erdos332.Returns
open Interlock Set Filter
set_option autoImplicit false

def Overlay (S T : Set ℕ) (h : ℕ) : Set ℕ :=
  {z | (∃ p ∈ S, z = p ∨ z = p+h) ∨ z ∈ T}

def Channel (S T : Set ℕ) (h r N : ℕ) : Prop :=
  ∃ p ∈ S, ∃ t ∈ T, N ≤ p ∧ N ≤ t ∧
    ((p+r < t ∧ t ≤ p+r+h) ∨ (p ≤ t+r ∧ t+r < p+h))

def OpenCuts (S T : Set ℕ) (h : ℕ) : Prop :=
  ∀ᶠ r in atTop, ∀ N, Channel S T h r N

variable {S T X Y A : Set ℕ} {a b h C N r : ℕ}

theorem pp (p : ℕ) (hp : p ∈ S) (T : Set ℕ) (h : ℕ) :
    {p,p+h} ⊆ Overlay S T h :=
  Set.insert_subset (Or.inl ⟨p,hp,Or.inl rfl⟩)
    (Set.singleton_subset_iff.mpr (Or.inl ⟨p,hp,Or.inr rfl⟩))

theorem mesh_raise (m : Mesh X Y h) (le : h ≤ C) : Mesh X Y C := by
  intro u v w z s t o
  rcases m u v w z s t o with ⟨p,g,b⟩|⟨p,g,b⟩
  · exact Or.inl ⟨p,g,by omega⟩
  · exact Or.inr ⟨p,g,by omega⟩

theorem Channel.step (ch : Channel S T h r N) (le : h ≤ C) :
    Step (Overlay S T h) C N r (r+1) := by
  obtain ⟨p,hp,t,ht,pn,tn,z⟩ := ch
  have one : {t} ⊆ Overlay S T h := Set.singleton_subset_iff.mpr (Or.inr ht)
  have both := pp p hp T h
  have late : ∀ i ∈ ({p,p+h} : Set ℕ), N ≤ i := by
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff]; intro i g; omega
  have m := mesh_raise (singleton_pair p t h) le
  rcases z with z|z
  · exact ⟨{t},{p,p+h},finite_singleton _,(finite_singleton _).insert _,one,both,
      by simpa using tn,late,m,⟨t,rfl,p+h,by simp,by omega⟩,⟨t,rfl,p,by simp,by omega⟩⟩
  · exact ⟨{p,p+h},{t},(finite_singleton _).insert _,finite_singleton _,both,one,
      late,by simpa using tn,m.symm,⟨p,by simp,t,rfl,by omega⟩,⟨p+h,by simp,t,rfl,by omega⟩⟩

theorem initial {p t : ℕ} (a : p ∈ A) (b : t ∈ A) (l : N ≤ p)
    (sr : p+r < t) (sc : t ≤ p+C) : Reach A C N (r+1) := by
  have eq : p+(t-p)=t := by omega
  have m := mesh_raise (singleton_pair p t (t-p)) (show t-p ≤ C by omega)
  rw [eq] at m
  refine .push .start ⟨{t},{p,t},finite_singleton _,(finite_singleton _).insert _,
    Set.singleton_subset_iff.mpr b,Set.insert_subset a (Set.singleton_subset_iff.mpr b),
    ?_,?_,m,⟨t,rfl,t,by simp,by omega⟩,⟨t,rfl,p,by simp,by omega⟩⟩
  · simpa using (show N ≤ t by omega)
  · simp only [Set.mem_insert_iff,Set.mem_singleton_iff]; intro i g; omega

theorem OpenCuts.test (k : OpenCuts S T h) : Test (Overlay S T h) := by
  obtain ⟨b,hb⟩ := eventually_atTop.mp k
  refine ⟨b+h+1,by omega,?_⟩
  intro N
  have base : Reach (Overlay S T h) (b+h+1) N (b+1) := by
    obtain ⟨p,hp,t,ht,pn,tn,z⟩ := hb b le_rfl N
    have mt : t ∈ Overlay S T h := Or.inr ht
    rcases z with z|z
    · exact initial (Or.inl ⟨p,hp,Or.inl rfl⟩) mt pn z.1 (by omega)
    · exact initial mt (show p+h ∈ Overlay S T h from Or.inl ⟨p,hp,Or.inr rfl⟩)
        tn z.2 (by omega)
  have more : ∀ i, Reach (Overlay S T h) (b+h+1) N (b+1+i) := by
    intro i
    induction i with
    | zero => exact base
    | succ i ih => exact .push ih ((hb (b+1+i) (by omega) N).step (by omega))
  exact ⟨b+1+N,by omega,more N⟩

end Erdos332.Returns

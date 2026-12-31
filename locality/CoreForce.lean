import CoreSlots

/-! The maximal family of single samples valid at a prescribed least gap bound. -/
namespace Erdos332.Probe
open Set Erdos332.Patch
open scoped Classical
noncomputable section
set_option autoImplicit false

theorem controlled {M : ℕ} {T A : Set ℕ} (ht : ¬run M T)
    (hr : ∀ d : ℕ, 0 < d → d ∉ T → (d:ℤ) ∈ D_A A) :
    bound M A := by
  have pos (d : ℕ) (hd : 0 < d) :
      ∃ s ∈ D_A A, (d:ℤ) ≤ s ∧ s < (d:ℤ)+M := by
    have h : ¬∀ i < M, d+i ∈ T := fun h => ht ⟨d,hd,h⟩
    obtain ⟨i,hi⟩ := not_forall.mp h
    have h' := not_imp.mp hi
    exact ⟨_,hr _ (by omega) h'.2,by omega,by omega⟩
  intro z
  by_cases hz : 0 < z
  · obtain ⟨s,hs,h1,h2⟩ := pos z.toNat (by omega)
    exact ⟨_,hs,by omega,by omega⟩
  by_cases hh : 0 < z+M
  · obtain ⟨s,hs,_⟩ := pos 1 (by decide)
    exact ⟨0,zero_mem hs,by omega,hh⟩
  obtain ⟨s,hs,h1,h2⟩ := pos (1-z-M).toNat (by omega)
  exact ⟨-s,Patch.flip _ _ hs,by omega,by omega⟩

def exactInput (M : ℕ) (A : Set ℕ) := A ⊆ C ∧ bound M A ∧ ∀ k < M, ¬bound k A

def hit (A F : Set ℕ) := ∃ t : ℕ, ∃ x ∈ F, ∃ y ∈ F, x < y ∧ t+x ∈ A ∧ t+y ∈ A

theorem realize_omissions {T : Set ℕ} {M : ℕ} (ht : roomy T) (hn : ¬run M T)
    (hw : ∃ L : ℕ, 0 < L ∧ ∀ i, i+1 < M → L+i ∈ T) :
    ∃ A : Set ℕ, exactInput M A ∧ ∀ d ∈ distances A, d ∉ T := by
  obtain ⟨A,hc,ha,hr⟩ := exact_slots ht
  obtain ⟨L,hl,hh⟩ := hw
  refine ⟨A,⟨hc,controlled hn hr,?_⟩,ha⟩
  intro k hk h
  obtain ⟨z,hz,h1,h2⟩ := h L
  let i := (z-L).toNat
  have he : z = ((L+i:ℕ):ℤ) := by unfold i; omega
  obtain ⟨a,b,hA,hB,_,_,hh'⟩ := (mem_iff _ _).mp hz 0
  exact ha (L+i) ⟨by omega,b,hB,by rwa [show b+(L+i)=a by omega]⟩ (hh i (by omega))

theorem witness_length {A F : Set ℕ} (h : hit A F) :
    ∃ d ∈ distances F, d ∈ distances A := by
  obtain ⟨t,x,hx,y,hy,l,h1,h2⟩ := h
  exact ⟨y-x,⟨by omega,x,hx,by rwa [show x+(y-x)=y by omega]⟩,
    by omega,t+x,h1,by rwa [show t+x+(y-x)=t+y by omega]⟩

theorem has_hit {M : ℕ} {F A : Set ℕ} (h : bound M A) (hr : run M (distances F)) :
    hit A F := by
  obtain ⟨d,hd,hh⟩ := hr
  obtain ⟨z,hz,h1,h2⟩ := h d
  let i := (z-d).toNat
  have he : z = ((d+i:ℕ):ℤ) := by unfold i; omega
  obtain ⟨p,x,hx,hy⟩ := hh i (by unfold i; omega)
  obtain ⟨a,b,ha,hb,_,hbx,hz'⟩ := (mem_iff _ _).mp hz x
  exact ⟨b-x,x,hx,_,hy,by omega,by rwa [show b-x+x=b by omega],
    by rwa [show b-x+(x+(d+i))=a by omega]⟩

theorem finite_lengths {F : Set ℕ} (hf : F.Finite) : (distances F).Finite := by
  obtain ⟨B,hB⟩ := hf.bddAbove
  apply (finite_Iic B).subset
  rintro d ⟨_,x,_,hx⟩
  have : x+d ≤ B := hB hx
  exact mem_Iic.mpr (by omega)

/-- All single tests which are guaranteed on the sparse subclass.
No restriction on sample size, location or shape. -/
theorem mandatory {M : ℕ} (hm : 0 < M) {F : Set ℕ} (hf : F.Finite) :
    (∀ A : Set ℕ, exactInput M A → hit A F) ↔ run M (distances F) := by
  refine ⟨fun h => ?_,fun hr _ ha => has_hit ha.2.1 hr⟩
  by_contra hn
  obtain ⟨B,hB⟩ := (finite_lengths hf).bddAbove
  let L := B+2
  let T := distances F ∪ Ico L (L+(M-1))
  have ft : T.Finite := (finite_lengths hf).union (finite_Ico _ _)
  have short : ¬run M T := by
    rintro ⟨d,hd,h'⟩
    have start : d ∈ T := by simpa using h' 0 hm
    rcases start with h0|h0
    · have hdb : d ≤ B := hB h0
      apply hn
      refine ⟨d,hd,?_⟩
      intro i hi
      rcases h' i hi with a|a
      · exact a
      rw [mem_Ico] at a
      have hb : B+1 ∈ T := by
        have := h' (B+1-d) (by unfold L at *; omega)
        rwa [show d+(B+1-d)=B+1 by omega] at this
      rcases hb with b|b
      · have : B+1 ≤ B := hB b
        omega
      rw [mem_Ico] at b
      unfold L at *
      omega
    · rw [mem_Ico] at h0
      rcases h' (M-1) (by omega) with a|a
      · have : d+(M-1) ≤ B := hB a
        unfold L at *
        omega
      rw [mem_Ico] at a
      omega
  have hw : ∃ L : ℕ, 0 < L ∧ ∀ i, i+1 < M → L+i ∈ T :=
    ⟨L,by unfold L; omega,fun i hi => Or.inr (mem_Ico.mpr ⟨by omega,by omega⟩)⟩
  obtain ⟨A,he,ha⟩ := realize_omissions (finite_room ft) short hw
  obtain ⟨d,hf',ha'⟩ := witness_length (h A he)
  exact ha d ha' (Or.inl hf')

end
end Erdos332.Probe

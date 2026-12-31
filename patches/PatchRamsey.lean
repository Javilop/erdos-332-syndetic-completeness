import PatchClique

/-! Working directly on sets, with a deliberately coarse Ramsey bound. -/
namespace Erdos332.Patch
open Set
open scoped Classical
noncomputable section
set_option autoImplicit false

def containsFree (S : Set ℤ) (F : Set ℕ) (H : ℕ) : Prop :=
  ∃ W ⊆ F, free S W ∧ H ≤ W.ncard

def absent (S : Set ℤ) (F : Set ℕ) (x : ℕ) := {y | y ∈ F ∧ y ≠ x ∧ (x:ℤ) - y ∉ S}

theorem extend_free {S : Set ℤ} (hs : reflected S) {F : Set ℕ} (hf : F.Finite)
    {x : ℕ} (hx : x ∈ F) {H : ℕ} (h : containsFree S (absent S F x) H) :
    containsFree S F (H+1) := by
  obtain ⟨W,hw,hr,hc⟩ := h
  have hh : W ⊆ F := fun _ hy => (hw hy).1
  have nh : x ∉ W := fun hy => (hw hy).2.1 rfl
  refine ⟨insert x W,insert_subset hx hh,?_,?_⟩
  · rintro a (rfl|ha) b (rfl|hb) hn
    · exact (hn rfl).elim
    · exact (hw hb).2.2
    · intro hd
      exact (hw ha).2.2 (by rw [show (b:ℤ)-a = -((a:ℤ)-b) by omega]; exact hs _ hd)
    · exact hr _ ha _ hb hn
  · rw [ncard_insert_of_notMem nh (hf.subset hh)]
    omega

theorem ramsey {S T : Set ℤ} (hs : reflected S) (ht : reflected T)
    (n h k : ℕ) (hn : h+k ≤ n) {F : Set ℕ} (hf : F.Finite)
    (hb : free (S ∩ T) F) (hc : 2^n ≤ F.ncard) : containsFree S F h ∨ containsFree T F k := by
  induction n generalizing h k F with
  | zero =>
    by_cases hz : h = 0
    · exact Or.inl ⟨∅,empty_subset _,by simp [free],by omega⟩
    omega
  | succ n ih =>
    by_cases hz : h = 0
    · exact Or.inl ⟨∅,empty_subset _,by simp [free],by omega⟩
    by_cases hw : k = 0
    · exact Or.inr ⟨∅,empty_subset _,by simp [free],by omega⟩
    obtain ⟨x,hx⟩ := (ncard_pos hf).mp (lt_of_lt_of_le (Nat.pow_pos (by decide)) hc)
    have ss : absent S F x ⊆ F := fun _ hy => hy.1
    have st : absent T F x ⊆ F := fun _ hy => hy.1
    have sc : F ⊆ insert x (absent S F x ∪ absent T F x) := by
      intro y hy
      by_cases he : y = x
      · exact Or.inl he
      right
      by_cases hy' : (x:ℤ)-y ∈ S
      · exact Or.inr ⟨hy,he,fun hy'' => hb x hx y hy (Ne.symm he) ⟨hy',hy''⟩⟩
      exact Or.inl ⟨hy,he,hy'⟩
    have cl := (ncard_le_ncard sc (((hf.subset ss).union (hf.subset st)).insert x)).trans
      (ncard_insert_le _ _)
    have cu := ncard_union_le (absent S F x) (absent T F x)
    rw [pow_succ] at hc
    by_cases hl : 2^n ≤ (absent S F x).ncard
    · rcases ih (h-1) k (by omega) (hf.subset ss)
          (fun _ hy _ hz => hb _ (ss hy) _ (ss hz)) hl with hi|⟨W,ha,hr,hc⟩
      · left
        have := extend_free hs hf hx hi
        rwa [Nat.sub_add_cancel (by omega : 1 ≤ h)] at this
      exact Or.inr ⟨W,ha.trans ss,hr,hc⟩
    rcases ih h (k-1) (by omega) (hf.subset st)
        (fun _ hy _ hz => hb _ (st hy) _ (st hz)) (by omega) with ⟨W,ha,hr,hc⟩|hi
    · exact Or.inl ⟨W,ha.trans st,hr,hc⟩
    right
    have := extend_free ht hf hx hi
    rwa [Nat.sub_add_cancel (by omega : 1 ≤ k)] at this

theorem weaken_floor {p q n : ℕ} (hp : p ≤ q) : fan q n ⊆ fan p n := by
  induction n with
  | zero => exact Subset.rfl
  | succ n ih =>
    rintro x ⟨y,hy,rfl|⟨h,rfl⟩⟩
    · exact ⟨_,ih hy,Or.inl rfl⟩
    · exact ⟨_,ih hy,Or.inr ⟨hp.trans h,rfl⟩⟩

def goodRelation (S : Set ℤ) := reflected S ∧ ∃ q H, boundedFree S q H

theorem combine {S T : Set ℤ} (hs : goodRelation S) (ht : goodRelation T) :
    goodRelation (S ∩ T) := by
  obtain ⟨hs,p,h,hp⟩ := hs
  obtain ⟨ht,q,k,hq⟩ := ht
  refine ⟨fun _ h => ⟨hs _ h.1,ht _ h.2⟩,max p q,2^(h+k),?_⟩
  intro m F hf hc hb
  rcases ramsey hs ht (h+k) h k le_rfl ((fan_finite _ _).subset hf) hb hc with
    ⟨W,hw,hr,hc⟩|⟨W,hw,hr,hc⟩
  · exact hp m W ((hw.trans hf).trans (weaken_floor (le_max_left _ _))) hc hr
  exact hq m W ((hw.trans hf).trans (weaken_floor (le_max_right _ _))) hc hr

theorem all_good : goodRelation Set.univ := by
  refine ⟨fun _ _ => mem_univ _,0,2,?_⟩
  intro m F hf hc hb
  obtain ⟨x,hx,y,hy,hn⟩ := (one_lt_ncard ((fan_finite _ _).subset hf)).mp hc
  exact hb _ hx _ hy hn (mem_univ _)

theorem several {ι : Type} {I : Set ι} (hi : I.Finite) (S : ι → Set ℤ)
    (h : ∀ i ∈ I, goodRelation (S i)) : goodRelation {z | ∀ i ∈ I, z ∈ S i} := by
  induction I, hi using Set.Finite.induction_on with
  | empty => simpa using all_good
  | @insert a I hn _ ih =>
    have he : {z | ∀ i ∈ insert a I, z ∈ S i} = S a ∩ {z | ∀ i ∈ I, z ∈ S i} := by
      ext z
      simp
    rw [he]
    exact combine (h a (mem_insert _ _)) (ih fun i hi => h i (mem_insert_of_mem _ hi))

theorem simultaneous {ι : Type} [Finite ι] (A : ι → Set ℕ)
    (h : ∀ i, ∃ q H, lateSamples (A i) q H 2) :
    HasBoundedGaps {z | ∀ i, z ∈ D_A (A i)} := by
  have hh (i : ι) : goodRelation (D_A (A i)) := by
    obtain ⟨q,H,hx⟩ := h i
    exact ⟨flip _,q,H,sample_bound hx le_rfl⟩
  have hu : goodRelation {z | ∀ i, z ∈ D_A (A i)} := by
    simpa using several (@Set.finite_univ ι _) (fun i => D_A (A i)) (fun i _ => hh i)
  obtain ⟨hr,_,_,hb⟩ := hu
  exact force hr hb

end
end Erdos332.Patch

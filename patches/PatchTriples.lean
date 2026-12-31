import PatchSpans

/-! Patterns coming from nonedges of an arbitrary graph.
A single translation of each three-point test suffices. -/
namespace Erdos332.Patch
open Set
open scoped Classical
noncomputable section
set_option autoImplicit false

def triples (E : ℕ → ℕ → Prop) : Set (Set ℕ) :=
  {F | ∃ a x y : ℕ, 0 < x ∧ 0 < y ∧ E x y ∧ F = {a, a+x, a+x+y}}

def containsTriple (T : Set ℕ) (E : ℕ → ℕ → Prop) :=
  ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ E x y ∧ x ∈ T ∧ y ∈ T ∧ x+y ∈ T

theorem finite_triples (E : ℕ → ℕ → Prop) : finiteTests (triples E) := by
  rintro _ ⟨a,x,y,hx,hy,_,rfl⟩
  have hf : ({a,a+x,a+x+y} : Set ℕ).Finite := by simp
  exact ⟨hf,(one_lt_ncard hf).mpr ⟨a,by simp,a+x,by simp,by omega⟩⟩

theorem span_triples (T : Set ℕ) (E : ℕ → ℕ → Prop) :
    fixedSpan (triples E) T ↔ containsTriple T E := by
  constructor
  · rintro ⟨d,h⟩
    obtain ⟨_,⟨a,x,y,hx,hy,he,rfl⟩,_,_,_,_,_,_,_,_,ht⟩ := h 0
    have h1 := ht a (by simp) (a+x) (by simp) (by omega)
    have h2 := ht (a+x) (by simp) (a+x+y) (by simp) (by omega)
    have h3 := ht a (by simp) (a+x+y) (by simp) (by omega)
    exact ⟨x,y,hx,hy,he,by rwa [show x = a+x-a by omega],
      by rwa [show y = a+x+y-(a+x) by omega],by rwa [show x+y = a+x+y-a by omega]⟩
  rintro ⟨x,y,hx,hy,he,ht,hu,hv⟩
  refine ⟨x+y,fun N => ?_⟩
  let a := N+1
  refine ⟨{a,a+x,a+x+y},⟨a,x,y,hx,hy,he,rfl⟩,a,by simp,a+x+y,by simp,
    by omega,by omega,by omega,?_,?_⟩
  · intro z hz
    simp only [mem_insert_iff, mem_singleton_iff] at hz
    omega
  intro u h1 v h2 hl
  simp only [mem_insert_iff, mem_singleton_iff] at h1 h2
  have hh : v-u = x ∨ v-u = y ∨ v-u = x+y := by omega
  rcases hh with hh|hh|hh <;> rw [hh] <;> assumption

theorem triples_iff (E : ℕ → ℕ → Prop) :
    (∀ A, two A (triples E) → HasBoundedGaps (D_A A)) ↔
      ∀ T, thick T → containsTriple T E := by
  rw [exactly _ (finite_triples E)]
  exact forall_congr' fun T => imp_congr_right fun _ => span_triples _ _

def complementLabels (R : ℕ → ℕ → Prop) (x y : ℕ) : Prop := ¬R x.sqrt y.sqrt

def clique (R : ℕ → ℕ → Prop) :=
  ∃ g : ℕ → ℕ, StrictMono g ∧ ∀ i j, i ≠ j → R (g i) (g j)

theorem clique_avoids {R : ℕ → ℕ → Prop} (hr : ∀ i, R i i) (h : clique R) :
    ∃ T, thick T ∧ ¬containsTriple T (complementLabels R) := by
  obtain ⟨g,hg,hc⟩ := h
  let T := {x : ℕ | x.sqrt ∈ range g}
  refine ⟨T,?_,?_⟩
  · intro M
    let j := g M
    have hm : M ≤ j := hg.id_le M
    refine ⟨j*j,fun d hd hl => ⟨M,?_⟩⟩
    have hlow : j ≤ d.sqrt := Nat.le_sqrt.mpr (by omega)
    have hhi : d.sqrt < j+1 := by
      by_contra! h'
      have := Nat.le_sqrt.mp h'
      rw [Nat.succ_mul,Nat.mul_succ] at this
      omega
    change j = _
    omega
  rintro ⟨x,y,_,_,he,⟨i,hi⟩,⟨j,hj⟩,_⟩
  apply he
  rw [← hi,← hj]
  rcases eq_or_ne i j with rfl|hn
  · exact hr _
  exact hc i j hn

theorem chain_in (T : Set ℕ) (h : thick T) :
    ∃ u : ℕ → ℕ, StrictMono u ∧ StrictMono (fun i => (u i).sqrt) ∧
      (∀ i, 0 < u i ∧ u i ∈ T) ∧ ∀ i j, i < j → u i + u j ∈ T := by
  have ex (x : ℕ) : ∃ y : ℕ, x < y ∧ x.sqrt < y.sqrt ∧ y ∈ T ∧ ∀ a ≤ x, a+y ∈ T := by
    let q := (x.sqrt+1)*(x.sqrt+1)
    obtain ⟨t,ht⟩ := h (q+x+x+1)
    exact ⟨t+q+x+1,by omega,Nat.le_sqrt.mpr (by change q ≤ _; omega),
      ht _ (by omega) (by omega),fun a ha => ht _ (by omega) (by omega)⟩
  choose sel hs using ex
  let u : ℕ → ℕ := Nat.rec (motive := fun _ => ℕ) (sel 0) (fun _ z => sel z)
  have succ (n : ℕ) : u (n+1) = sel (u n) := rfl
  have hu : StrictMono u := strictMono_nat_of_lt_succ fun i => (hs (u i)).1
  have hv : StrictMono (fun i => (u i).sqrt) :=
    strictMono_nat_of_lt_succ fun i => (hs (u i)).2.1
  refine ⟨u,hu,hv,?_,?_⟩
  · rintro (_|i)
    · exact ⟨(hs 0).1,(hs 0).2.2.1⟩
    exact ⟨Nat.zero_lt_of_lt (hs (u i)).1,(hs (u i)).2.2.1⟩
  rintro i (_|j) hij
  · omega
  rw [succ]
  exact (hs (u j)).2.2.2 _ (hu.monotone (by omega))

theorem graph_classification (R : ℕ → ℕ → Prop) (hr : ∀ i, R i i) (sy : ∀ i j, R i j → R j i) :
    (∀ A, two A (triples (complementLabels R)) → HasBoundedGaps (D_A A)) ↔ ¬clique R := by
  rw [triples_iff]
  constructor
  · intro h hc
    obtain ⟨T,ht,hb⟩ := clique_avoids hr hc
    exact hb (h T ht)
  intro h T ht
  by_contra hf
  obtain ⟨u,_,h1,h2,h3⟩ := chain_in T ht
  have rel (i j : ℕ) (hl : i < j) : R (u i).sqrt (u j).sqrt := by
    by_contra hn
    exact hf ⟨_,_,(h2 i).1,(h2 j).1,hn,(h2 i).2,(h2 j).2,h3 i j hl⟩
  apply h
  refine ⟨_,h1,fun i j he => ?_⟩
  rcases lt_or_gt_of_ne he with hl|hl
  · exact rel i j hl
  exact sy _ _ (rel j i hl)

end
end Erdos332.Patch

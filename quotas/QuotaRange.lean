import QuotaMarks

/-! Exact range of missing sets and the non-uniform forcing test. -/
namespace Erdos332.Quota
set_option autoImplicit false

variable {e : ℕ → ℕ} {G : Graph} {A T : Set ℕ} {d : ℕ}

theorem isolated (he : emitter e G) (hd : 0 < d)
    {B : Set ℕ} (hm : (d : ℤ) ∈ D_A (e '' B)) :
    ∃ i, 2*i+1 ∈ B ∧ inside e i = d := by
  obtain ⟨_,_,⟨j,hj,rfl⟩,⟨i,_,rfl⟩,_,hy,heq⟩ := (mem_iff _ _).mp hm (e (2*d))
  have hi := he.inc.le_iff_le.mp hy
  have hij := he.inc.lt_iff_lt.mp (show e i < e j by omega)
  let t := i/2
  have ht : 2*t ≤ i ∧ i ≤ 2*t+1 ∧ d ≤ t := by unfold t; omega
  have hu : j < 2*(t+1) := by
    by_contra htj
    have hs := he.sep t
    have hl := he.inc.monotone ht.2.1
    have hr := he.inc.monotone (le_of_not_gt htj)
    omega
  have hi' : 2*t = i := by omega
  have hj' : 2*t+1 = j := by omega
  refine ⟨t,by rwa [hj'],?_⟩
  unfold inside
  rw [hj',hi']
  omega

theorem trace_avoids (he : emitter e G) (ht : independent G T) (hp : positive T) :
    avoids (traceSet e T) T := by
  intro d hd hm
  obtain ⟨i,hi,heq⟩ := isolated he (hp d hd) hm
  exact keep_label he ht i hi (by rwa [heq])

theorem trace_has (he : emitter e G) (hg : available G)
    (hd : 0 < d) (hn : d ∉ T) : (d : ℤ) ∈ D_A (traceSet e T) := by
  apply (mem_iff _ _).mpr
  intro N
  obtain ⟨y,hy⟩ := hg d hd
  obtain ⟨t,ht,hl⟩ := he.repeated _ _ hy N
  let j := start t
  have h1 : leftLabel e j = d :=
    (hl j le_rfl (start_strict (Nat.lt_succ_self _))).1
  have him : 2*(2*j)+1 ∈ retain e T := by
    rw [show 2*(2*j)+1 = 4*j+1 by omega,first_odd,h1]
    exact hn
  have hn' : t ≤ j := start_strict.id_le t
  have h2 : N ≤ e (2*(2*j)) :=
    le_trans (show N ≤ 2*(2*j) by omega) (he.inc.id_le _)
  have h3 : e (2*(2*j)) < e (2*(2*j)+1) := he.inc (Nat.lt_succ_self _)
  refine ⟨_,_,⟨_,him,rfl⟩,⟨2*(2*j),even_in e T _,rfl⟩,h2.trans h3.le,h2,?_⟩
  unfold leftLabel inside at h1
  omega

def missing (A : Set ℕ) : Set ℕ := {d | 0 < d ∧ (d : ℤ) ∉ D_A A}

theorem graph_range (he : emitter e G) (hg : available G) (hp : positive T) :
    independent G T ↔ ∃ A, A ⊆ Set.range e ∧ majority e A ∧
      (∀ j, hits (e ⁻¹' A) (4*j) = 3*j) ∧ missing A = T := by
  constructor
  · intro ht
    obtain ⟨hc,hm⟩ := readings he.inc T
    refine ⟨traceSet e T,Set.image_subset_range _ _,hm,hc,?_⟩
    ext d
    constructor
    · intro hd
      by_contra hn
      exact hd.2 (trace_has he hg hd.1 hn)
    intro hd
    exact ⟨hp d hd,trace_avoids he ht hp d hd⟩
  rintro ⟨A,_,ha,_,rfl⟩
  exact one_edge he ha (fun _ hd => hd.2)

theorem graph_criterion (he : emitter e G) :
    controls G ↔ ∀ A, majority e A → HasBoundedGaps (D_A A) := by
  refine ⟨fun h _ hA => graph_forces he h hA,?_⟩
  intro h T hp hk ht
  exact (obstruction _).mpr ⟨T,hp,hk,trace_avoids he ht hp⟩ (h _ (readings he.inc T).2)

theorem graph_width (he : emitter e G) {m : ℕ} (hm : 0 < m) :
    (∀ z : ℕ, 0 < z → ¬independent G (Set.Ico z (z+m))) ↔
      ∀ A, majority e A → exactWidth A m := by
  constructor
  · intro h A hA
    apply (unsigned hm).mpr
    intro z hz
    by_contra hn
    exact h z hz (one_edge he hA (fun d hd hD => hn ⟨d,hD,hd.1,hd.2⟩))
  intro h z hz hi
  have hp : positive (Set.Ico z (z+m)) := fun _ h => lt_of_lt_of_le hz h.1
  obtain ⟨d,hd,hl,hr⟩ := (unsigned hm).mp (h _ (readings he.inc (Set.Ico z (z+m))).2) z hz
  exact trace_avoids he hi hp d ⟨hl,hr⟩ hd

end Erdos332.Quota

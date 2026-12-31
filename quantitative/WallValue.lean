import WallCover

/-! Best uniform bound and the role of literal pairs in a two-hit rule. -/
namespace Erdos332.Probe
open Set Erdos332.Patch
open scoped Classical
noncomputable section
set_option autoImplicit false

def certificate (P : Set (Set ℕ)) (B : ℕ) :=
  ∀ n : ℕ, 0 < n → fixedSpan P (Ico n (n+B))

theorem certifies {P : Set (Set ℕ)} {B : ℕ} (h : certificate P B)
    (A : Set ℕ) (ha : two A P) : bound B A := by
  apply controlled (T:={d : ℕ | (d:ℤ) ∉ D_A A}) _ (fun _ _ hn => not_not.mp hn)
  rintro ⟨n,hn,hr⟩
  obtain ⟨b,hb⟩ := cutoffs A
  obtain ⟨K,hK⟩ := ((finite_Iic (n+B)).image b).exists_le
  obtain ⟨_,hs⟩ := h n hn
  obtain ⟨F,hF,a,_,_,_,_,_,hl,hlo,ht⟩ := hs K
  obtain ⟨t,x,hx,y,hy,hl',h1,h2⟩ := ha F hF
  obtain ⟨l,u⟩ := ht x hx y hy hl'
  have lo : n ≤ y-x := l
  have up : y-x < n+B := u
  have hm : ((y-x:ℕ):ℤ) ∉ D_A A := by
    have hh := hr (y-x-n) (by omega)
    rw [show n+(y-x-n)=y-x by omega] at hh
    exact hh
  have hv := hb _ hm _ h1 (by rwa [show t+x+(y-x)=t+y by omega])
  have hw := hK _ (mem_image_of_mem b
    (show y-x ∈ Iic (n+B) from mem_Iic.mpr (by omega)))
  have := (hlo x hx).1
  omega

theorem certificate_counter {P : Set (Set ℕ)} (hf : finiteTests P)
    {B : ℕ} (h : ¬certificate P B) :
    ∃ A, two A P ∧ BanachZero A ∧ ¬bound B A := by
  unfold certificate at h
  push Not at h
  obtain ⟨n,hn,hs⟩ := h
  have hn' := mt (span_iff hf _).mp hs
  obtain ⟨b,hb⟩ := not_forall.mp hn'
  refine ⟨islands (Ico n (n+B)) b,install hb,islands_zero _ _,?_⟩
  intro h'
  obtain ⟨z,hz,h1,h2⟩ := h' n
  have hv : z.toNat ∈ Ico n (n+B) := by rw [mem_Ico]; omega
  apply avoids b (show 0 < z.toNat by omega) hv
  rwa [show (z.toNat:ℤ)=z by omega]

theorem best_uniform_bound {P : Set (Set ℕ)} (hf : finiteTests P) (B : ℕ) :
    (∀ A, two A P → bound B A) ↔ certificate P B :=
  ⟨fun h => Classical.byContradiction fun hn => by
      obtain ⟨A,ha,_,he⟩ := certificate_counter hf hn
      exact he (h A ha), certifies⟩

def latePair (P : Set (Set ℕ)) (d : ℕ) :=
  0 < d ∧ ∀ N : ℕ, ∃ a > N, ({a,a+d} : Set ℕ) ∈ P

theorem two_only (P : Set (Set ℕ)) (n B : ℕ) (hn : B ≤ n) :
    fixedSpan P (Ico n (n+B)) ↔ ∃ d ∈ Ico n (n+B), latePair P d := by
  constructor
  · rintro ⟨d,h⟩
    obtain ⟨F,_,a,ha,b,hb,l,e,_,_,ht⟩ := h 0
    refine ⟨d,e ▸ ht a ha b hb l,by omega,?_⟩
    intro N
    obtain ⟨G,hG,u,hu,v,hv,hl,he,hN,hc,hT⟩ := h N
    refine ⟨u,hN,?_⟩
    have eq : G = {u,u+d} := by
      ext z
      simp only [mem_insert_iff,mem_singleton_iff]
      constructor
      · intro hz
        by_cases h0 : z=u
        · exact Or.inl h0
        by_cases h1 : z=v
        · exact Or.inr (by omega)
        have := hc z hz
        have h2 : n ≤ z-u := (hT u hu z hz (by omega)).1
        have h3 : n ≤ v-z := (hT z hz v hv (by omega)).1
        have h4 : v-u < n+B := (hT u hu v hv hl).2
        omega
      · rintro (rfl|rfl)
        · exact hu
        · rwa [show u+d=v by omega]
    rwa [←eq]
  · rintro ⟨d,hd,h0,h⟩
    refine ⟨d,?_⟩
    intro N
    obtain ⟨a,ha,hf⟩ := h N
    refine ⟨{a,a+d},hf,a,by simp,a+d,by simp,by omega,by omega,ha,?_,?_⟩
    · simp only [mem_insert_iff,mem_singleton_iff]
      intro x hx
      omega
    · intro x hx y hy hxy
      simp only [mem_insert_iff,mem_singleton_iff] at hx hy
      rwa [show y-x=d by omega]

def pairCheck (P : Set (Set ℕ)) (b : ℕ) :=
  ∀ n ≥ b, ∃ d ∈ Ico n (n+b), latePair P d

theorem pair_lower {P : Set (Set ℕ)} {b : ℕ} (hb : 0 < b)
    (hc : certificate P b) : pairCheck P b :=
  fun n hn => (two_only P n b hn).mp (hc n (by omega))

theorem pair_upper {P : Set (Set ℕ)} {b : ℕ} (hb : 0 < b)
    (hs : pairCheck P b) : certificate P (2*b-1) := by
  intro n hn
  obtain ⟨d,hd,hp⟩ := hs (max n b) (le_max_right _ _)
  have hlo := hd.1
  have hhi := hd.2
  have hm : d ∈ Ico n (n+(2*b-1)) := mem_Ico.mpr (by omega)
  obtain ⟨e,he⟩ := (two_only P (max n b) b (le_max_right _ _)).mpr ⟨d,hd,hp⟩
  refine ⟨e,?_⟩
  intro N
  obtain ⟨F,hF,a,ha,c,hc,h1,h2,h3,h4,h5⟩ := he N
  refine ⟨F,hF,a,ha,c,hc,h1,h2,h3,h4,?_⟩
  intro x hx y hy hl
  have hg := h5 x hx y hy hl
  rw [mem_Ico] at hg ⊢
  omega

theorem uniform_iff_pairs {P : Set (Set ℕ)} (hf : finiteTests P) :
    (∃ B, 0 < B ∧ ∀ A, two A P → bound B A) ↔
      ∃ b, 0 < b ∧ pairCheck P b := by
  constructor
  · rintro ⟨B,hB,h⟩
    exact ⟨B,hB,pair_lower hB ((best_uniform_bound hf B).mp h)⟩
  · rintro ⟨b,hb,h⟩
    exact ⟨2*b-1,by omega,certifies (pair_upper hb h)⟩

end
end Erdos332.Probe

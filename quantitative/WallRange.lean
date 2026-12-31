import WallSharp

/-! The exact gap spectrum has no missing integers. All finite values can
be witnessed on inputs of zero upper Banach density. -/
namespace Erdos332.Probe
open Set Erdos332.Patch
open scoped Classical
noncomputable section
set_option autoImplicit false

theorem realize_avoided {P : Set (Set ℕ)} (hf : finiteTests P)
    (T : Set ℕ) (h : ¬fixedSpan P T) :
    ∃ A, two A P ∧ BanachZero A ∧ ∀ d : ℕ, 0 < d → ((d:ℤ) ∈ D_A A ↔ d ∉ T) := by
  obtain ⟨b,hb⟩ := not_forall.mp (mt (span_iff hf T).mp h)
  refine ⟨islands T b,install hb,islands_zero _ _,?_⟩
  intro d hd
  refine ⟨fun hm ht => avoids b hd ht hm,?_⟩
  intro ht
  apply (mem_iff _ _).mpr
  intro N
  obtain ⟨x,hx,h1,h2⟩ := put_pair (T:=T) (N:=N+1) b hd (fun h => (ht h).elim)
  exact ⟨x+d,x,h2,h1,by omega,by omega,by omega⟩

theorem forbidden_criterion {P : Set (Set ℕ)} (hf : finiteTests P) (T : Set ℕ) :
    (∃ A, two A P ∧ ∀ d : ℕ, 0 < d → ((d:ℤ) ∈ D_A A ↔ d ∉ T)) ↔
      ¬fixedSpan P T := by
  constructor
  · rintro ⟨A,h,hD⟩ hs
    obtain ⟨b,hb⟩ := cutoffs A
    obtain ⟨F,hF,ht⟩ := (span_iff hf T).mpr hs b
    obtain ⟨t,x,hx,y,hy,hl,h1,h2⟩ := h F hF
    obtain ⟨hd,hb'⟩ := ht x hx y hy hl
    have hm : ((y-x:ℕ):ℤ) ∉ D_A A := fun hg =>
      (hD (y-x) (by omega)).mp hg hd
    have hv := hb _ hm _ h1 (by rwa [show t+x+(y-x)=t+y by omega])
    omega
  · intro hn
    obtain ⟨A,h,_,he⟩ := realize_avoided hf T hn
    exact ⟨A,h,he⟩

theorem spectrum {P : Set (Set ℕ)} (hf : finiteTests P) (B : ℕ) :
    (∃ A, two A P ∧ BanachZero A ∧ bound (B+1) A ∧ ∀ k < B+1, ¬bound k A) ↔
      ¬certificate P B := by
  constructor
  · rintro ⟨A,h,_,_,hm⟩ hc
    exact hm B (by omega) (certifies hc A h)
  · intro hn
    unfold certificate at hn
    push Not at hn
    obtain ⟨n,hp,hn⟩ := hn
    obtain ⟨A,h,hz,he⟩ := realize_avoided hf (Ico n (n+B)) hn
    refine ⟨A,h,hz,controlled (T:=Ico n (n+B)) ?_ (fun d hd => (he d hd).mpr),?_⟩
    · rintro ⟨d,hd,ht⟩
      have h1 := ht 0 (by omega)
      have h2 := ht B (by omega)
      rw [mem_Ico] at h1 h2
      omega
    · intro k hk hk'
      obtain ⟨z,hz,h1,h2⟩ := hk' n
      apply (he z.toNat (by omega)).mp
      · rwa [show (z.toNat:ℤ)=z by omega]
      · rw [mem_Ico]
        omega

theorem uniform_boundary (M : ℕ) (hM : 0 < M) :
    (∃ P : ℕ → Set (Set ℕ), ∃ B : ℕ → ℕ,
      (∀ i, finiteTests (P i)) ∧
      (∀ i, ∀ A, two A (P i) → bound (B i) A) ∧
      (∀ A, exactInput M A → ∃ i, two A (P i))) ↔ M = 1 := by
  constructor
  · rintro ⟨P,B,hf,hs,h⟩
    by_contra hn
    obtain ⟨A,hA,hp⟩ := no_quantitative_menu (M:=M) (by omega) P
      (fun i F hF => (hf i F hF).1) B (fun i A _ => hs i A)
    obtain ⟨i,hi⟩ := h A hA
    exact hp i hi
  · rintro rfl
    refine ⟨fun _ => ladder 1 1,fun _ => 1,fun _ => ladder_finite (by decide),
      fun _ => certifies (ladder_pass (by decide) le_rfl),?_⟩
    intro A h
    refine ⟨0,?_⟩
    intro F hF
    have hf := ladder_finite (b:=1) (q:=1) (by decide) F hF
    obtain ⟨x,hx,y,hy,hl,_⟩ := endpoints hf.1 hf.2
    apply has_hit (M:=1) (F:=F) h.2.1
    refine ⟨y-x,by omega,?_⟩
    intro i hi
    exact ⟨by omega,x,hx,by rwa [show x+(y-x+i)=y by omega]⟩

end
end Erdos332.Probe

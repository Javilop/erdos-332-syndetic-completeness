import CoreForce

/-! Even countably many alternative rules cannot avoid the sample filter at large spacings. -/
namespace Erdos332.Probe
open Set Erdos332.Patch
open scoped Classical
noncomputable section
set_option autoImplicit false

def spaced (R : ℕ) (F : Set ℕ) := ∀ d ∈ distances F, R < d

def farPart (P : Set (Set ℕ)) (R : ℕ) := {F | F ∈ P ∧ spaced R F}

def avoidsRun (M : ℕ) (P : Set (Set ℕ)) :=
  ∀ R : ℕ, ∃ F ∈ P, spaced R F ∧ ¬run M (distances F)

theorem chooseStage {P : Set (Set ℕ)} {M : ℕ} (hf : ∀ F ∈ P, F.Finite)
    (h : avoidsRun M P) (R : ℕ) :
    ∃ F ∈ P, ∃ k : ℕ, (2*R+M < k ∧ ¬run M (distances F)) ∧
      ∀ d ∈ distances F, R+M < d ∧ d+R < 3^k := by
  obtain ⟨F,hF,hs,hr⟩ := h (R+M)
  obtain ⟨B,hB⟩ := (finite_lengths (hf F hF)).bddAbove
  let k := B+2*R+M+1
  have large : k < 3^k := Nat.lt_pow_self (by decide : 1 < 3)
  refine ⟨F,hF,k,⟨by unfold k; omega,hr⟩,fun d hd => ⟨hs d hd,?_⟩⟩
  have : d ≤ B := hB hd
  unfold k at *
  omega

theorem placeAll {M : ℕ} (P : ℕ → Set (Set ℕ)) (hf : ∀ i, ∀ F ∈ P i, F.Finite)
    (h : ∀ i, avoidsRun M (P i)) :
    ∃ T : Set ℕ, roomy T ∧ (∀ d < M, d ∈ T) ∧ ¬run M T ∧
      ∀ i, ∃ F ∈ P i, distances F ⊆ T := by
  choose F hF using fun i => chooseStage (hf i) (h i)
  choose k hk using fun i R => (hF i R).2
  let u := fun i R => 3^(k i R)+R+1
  let p := levels u M
  have step (i : ℕ) : p (i+1) = 3^(k i (p i))+p i+1 := rfl
  have sm : StrictMono p := strictMono_nat_of_lt_succ fun i => by
    rw [step]
    exact Nat.lt_succ_of_le (Nat.le_add_left _ _)
  let S := fun i => distances (F i (p i))
  have hs : ∀ i, ∀ d ∈ S i, p i+M < d ∧ d ≤ p (i+1) := by
    intro i d hd
    have := (hk i (p i)).2 d hd
    rw [step]
    omega
  let T := {d : ℕ | d < M ∨ ∃ i, d ∈ S i}
  refine ⟨T,?_,fun d hd => Or.inl hd,
    glue (p:=p) rfl sm hs (fun i => (hk i (p i)).1.2),?_⟩
  · intro n
    let l := k n (p n)
    have hl : 2*p n+M < l := (hk n (p n)).1.1
    have hp : n ≤ p n := sm.id_le n
    have large : l < 3^l := Nat.lt_pow_self (by decide : 1 < 3)
    refine ⟨l,by omega,?_⟩
    rintro d (hd|⟨j,hj⟩)
    · omega
    obtain ⟨h1,h2⟩ := hs j d hj
    rcases lt_trichotomy j n with hlt|heq|hgt
    · have h3 := sm.monotone (show j+1 ≤ n by omega)
      omega
    · subst j
      have h3 : d+p n < 3^l := ((hk n (p n)).2 d hj).2
      omega
    · have h3 := sm.monotone (show n+1 ≤ j by omega)
      have h4 : p (n+1) = 3^l+p n+1 := step n
      omega
  · intro i
    exact ⟨F i (p i),(hF i (p i)).1,fun _ hd => Or.inr ⟨i,hd⟩⟩

/-- No soundness assumption. All sample families may be infinite. -/
theorem eventual {M : ℕ} (P : ℕ → Set (Set ℕ)) (hf : ∀ i, ∀ F ∈ P i, F.Finite)
    (h : ∀ A, exactInput M A → ∃ i, two A (P i)) :
    ∃ i R, ∀ F ∈ farPart (P i) R, run M (distances F) := by
  by_contra hn
  have avoid : ∀ i, avoidsRun M (P i) := by
    intro i R
    by_contra he
    exact hn ⟨i,R,fun F hF => Classical.byContradiction fun hr =>
      he ⟨F,hF.1,hF.2,hr⟩⟩
  obtain ⟨T,ht,h0,hr,hw⟩ := placeAll P hf avoid
  obtain ⟨A,he,ha⟩ := realize_omissions ht hr
    ⟨1,by omega,fun i hi => h0 _ (by omega)⟩
  obtain ⟨i,hi⟩ := h A he
  obtain ⟨F,hF,hs⟩ := hw i
  obtain ⟨d,hf',ha'⟩ := witness_length (A:=A) (F:=F) (hi F hF)
  exact ha d ha' (hs hf')

end
end Erdos332.Probe

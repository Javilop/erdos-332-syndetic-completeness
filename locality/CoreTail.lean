import CoreMenu

/-! A countable choice of rules and cutoffs collapses to one common tail. -/
namespace Erdos332.Probe
open Set Erdos332.Patch
open scoped Classical
noncomputable section
set_option autoImplicit false

def spacedRule (P : ℕ → Set (Set ℕ)) (n : ℕ) :=
  farPart (P (Nat.unpair n).1) (Nat.unpair n).2

def individually (M : ℕ) (P : ℕ → Set (Set ℕ)) :=
  ∀ A, exactInput M A → ∃ i R, two A (farPart (P i) R)

def commonRun (M : ℕ) (P : ℕ → Set (Set ℕ)) :=
  ∃ i R, ∀ F ∈ farPart (P i) R, run M (distances F)

def collectively (M : ℕ) (P : ℕ → Set (Set ℕ)) :=
  ∃ i R, ∀ A, bound M A → two A (farPart (P i) R)

theorem one_tail {M : ℕ} (P : ℕ → Set (Set ℕ)) (hf : ∀ i, ∀ F ∈ P i, F.Finite)
    (h : individually M P) : commonRun M P := by
  have hh : ∀ A, exactInput M A → ∃ n, two A (spacedRule P n) := by
    intro A ha
    obtain ⟨i,R,hi⟩ := h A ha
    exact ⟨Nat.pair i R,by simpa [spacedRule] using hi⟩
  obtain ⟨n,k,hk⟩ := eventual (spacedRule P)
    (fun n F hf' => hf _ F hf'.1) hh
  refine ⟨(Nat.unpair n).1,max (Nat.unpair n).2 k,?_⟩
  rintro F ⟨hF,hs⟩
  exact hk F ⟨⟨hF,fun d hd => lt_of_le_of_lt (le_max_left _ _) (hs d hd)⟩,
    fun d hd => lt_of_le_of_lt (le_max_right _ _) (hs d hd)⟩

theorem universal_tail {M : ℕ} {P : ℕ → Set (Set ℕ)}
    (h : commonRun M P) : collectively M P := by
  obtain ⟨i,R,hi⟩ := h
  exact ⟨i,R,fun _ hb F hF => has_hit hb (hi F hF)⟩

theorem collapse (M : ℕ) (P : ℕ → Set (Set ℕ)) (hf : ∀ i, ∀ F ∈ P i, F.Finite) :
    (individually M P ↔ commonRun M P) ∧ (commonRun M P ↔ collectively M P) := by
  have h : collectively M P → individually M P := by
    rintro ⟨i,R,hs⟩ A ha
    exact ⟨i,R,hs A ha.2.1⟩
  exact ⟨⟨one_tail P hf,fun hc => h (universal_tail hc)⟩,
    ⟨universal_tail,fun hh => one_tail P hf (h hh)⟩⟩

theorem finite_far {P : Set (Set ℕ)} (hf : finiteTests P) (R : ℕ) :
    finiteTests (farPart P R) := fun F hF => hf F hF.1

theorem sound_far {P : Set (Set ℕ)} (hf : finiteTests P) (hs : sound P) (R : ℕ) :
    sound (farPart P R) := by
  apply (exactly _ (finite_far hf R)).mpr
  intro T ht
  let U := {d | d ∈ T ∧ R < d}
  have hu : thick U := by
    intro M
    obtain ⟨t,hh⟩ := ht (R+M)
    exact ⟨t+R,fun d h1 h2 => ⟨hh d (by omega) (by omega),by omega⟩⟩
  obtain ⟨d,h⟩ := (exactly _ hf).mp hs U hu
  refine ⟨d,?_⟩
  intro N
  obtain ⟨F,hF,a,ha,b,hb,h1,h2,h3,h4,h5⟩ := h N
  exact ⟨F,⟨hF,fun _ hl => (length_in h5 hl).2⟩,a,ha,b,hb,h1,h2,h3,h4,
    fun x hx y hy hxy => (h5 x hx y hy hxy).1⟩

theorem high_cost {M : ℕ} {P : ℕ → Set (Set ℕ)} (hf : ∀ i, finiteTests (P i))
    (hs : ∀ i, sound (P i)) (h : individually M P) :
    ∃ i, ∀ R, ∃ F ∈ farPart (P i) R, 2*M ≤ F.ncard := by
  obtain ⟨i,B,hb⟩ := one_tail P (fun i F hF => (hf i F hF).1) h
  refine ⟨i,?_⟩
  intro R
  let S := farPart (P i) B
  obtain ⟨d,hd⟩ := (exactly _ (finite_far (hf i) B)).mp
    (sound_far (hf i) (hs i) B) _ (wide M R)
  obtain ⟨F,hF,_,_,_,_,_,_,_,_,ht⟩ := hd 0
  refine ⟨F,⟨hF.1,fun e he => ?_⟩,costly (hf i F hF.1).1 ht (hb F hF)⟩
  have := above (length_in ht he)
  omega

end
end Erdos332.Probe

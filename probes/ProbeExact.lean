import PatchSpans

/-! A sequence of finite membership tests for *all* sets, with a bound on sample size. -/
namespace Erdos332.Probe
open Set Erdos332.Patch
open scoped Classical
noncomputable section
set_option autoImplicit false

def bound (M : ℕ) (A : Set ℕ) := ∀ z : ℤ, ∃ s ∈ D_A A, z ≤ s ∧ s < z+(M:ℤ)

def run (M : ℕ) (S : Set ℕ) := ∃ d : ℕ, 0 < d ∧ ∀ i < M, d+i ∈ S

def distances (F : Set ℕ) := {d : ℕ | 0 < d ∧ ∃ x ∈ F, x+d ∈ F}

def tests (M : ℕ) : Set (Set ℕ) :=
  {F | F.Finite ∧ F.ncard ≤ 2*M ∧ run M (distances F)}

theorem small_test {M : ℕ} (hm : 0 < M) : finiteTests (tests M) := by
  rintro F ⟨hf,_,d,_,hd⟩
  obtain ⟨p,x,hx,hy⟩ := hd 0 hm
  exact ⟨hf,(one_lt_ncard hf).mpr ⟨x,hx,_,hy,by omega⟩⟩

theorem accepts {M : ℕ} (A : Set ℕ) (h : bound M A) : two A (tests M) := by
  rintro F ⟨_,_,d,_,hd⟩
  obtain ⟨z,hz,h1,h2⟩ := h d
  let i := (z-d).toNat
  have he : z = ((d+i:ℕ):ℤ) := by unfold i; omega
  obtain ⟨p,x,hx,hy⟩ := hd i (by unfold i; omega)
  obtain ⟨a,b,ha,hb,_,hbx,hz'⟩ := (mem_iff _ _).mp hz x
  exact ⟨b-x,x,hx,_,hy,by omega,by rwa [show b-x+x=b by omega],
    by rwa [show b-x+(x+(d+i))=a by omega]⟩

/-- Adjoin a new pair to the right of an entire finite configuration.
Its two endpoints may be placed arbitrarily far beyond all previous ones. -/
theorem add_pair {T F : Set ℕ} (ht : thick T) (hf : F.Finite)
    (hs : trapped T F) {d : ℕ} (hd : 0 < d) (hd' : d ∈ T) :
    ∃ a : ℕ, (∀ x ∈ F, x < a) ∧ trapped T (insert a (insert (a+d) F)) := by
  obtain ⟨B,hB⟩ := hf.bddAbove
  obtain ⟨t,h⟩ := ht (1+B+d)
  let a := t+1+B
  have later (x : ℕ) (hx : x ∈ F) : x < a := by
    have := hB hx
    unfold a
    omega
  refine ⟨a,later,?_⟩
  rintro x (rfl|rfl|hx) y (rfl|rfl|hy) hxy
  · omega
  · rwa [Nat.add_sub_cancel_left]
  · have := later _ hy
    omega
  · omega
  · omega
  · have := later _ hy
    omega
  · have := hB hx
    exact h _ (by unfold a; omega) (by unfold a; omega)
  · have := hB hx
    exact h _ (by unfold a; omega) (by unfold a; omega)
  · exact hs _ hx _ hy hxy

theorem grow {T : Set ℕ} (ht : thick T) (d : ℕ) (hd : 0 < d)
    (m : ℕ) (h : ∀ i < m, d+i ∈ T) :
    ∃ F : Set ℕ, F.Finite ∧ F.ncard ≤ 2*m ∧ trapped T F ∧
      ∀ i < m, d+i ∈ distances F := by
  induction m with
  | zero =>
    exact ⟨∅,finite_empty,by simp,by simp [trapped],by simp⟩
  | succ m ih =>
    obtain ⟨F,hf,hb,hs,hh⟩ := ih (fun i hi => h i (by omega))
    obtain ⟨a,_,ha⟩ := add_pair ht hf hs (show 0 < d+m by omega) (h m (by omega))
    refine ⟨_,(hf.insert (a+(d+m))).insert a,?_,ha,?_⟩
    · have h1 := ncard_insert_le a (insert (a+(d+m)) F)
      have h2 := ncard_insert_le (a+(d+m)) F
      omega
    intro i hi
    by_cases he : i=m
    · subst i
      exact ⟨by omega,a,Or.inl rfl,Or.inr (Or.inl rfl)⟩
    obtain ⟨h0,x,hx,hy⟩ := hh i (by omega)
    exact ⟨h0,x,Or.inr (Or.inr hx),Or.inr (Or.inr hy)⟩

theorem succeeds {M : ℕ} (hm : 0 < M) :
    ∀ A : Set ℕ, two A (tests M) → HasBoundedGaps (D_A A) := by
  apply (exactly (tests M) (small_test hm)).mpr
  intro T ht
  obtain ⟨t,h⟩ := ht M
  obtain ⟨F,hf,hb,hs,hF⟩ := grow ht (t+1) (by omega) M
    (fun i hi => h _ (by omega) (by omega))
  obtain ⟨a,ha,b,hb',hlab,he⟩ := endpoints hf
    ((small_test hm F ⟨hf,hb,t+1,by omega,hF⟩).2)
  refine ⟨b-a,?_⟩
  intro N
  let q := N+1
  have sq : ∀ x ∈ F, q+x ∈ shift q F := fun _ hx => ⟨_,hx,rfl⟩
  refine ⟨shift q F,⟨hf.image _,by rwa [shift_size],t+1,by omega,?_⟩,q+a,sq a ha,q+b,
    sq b hb',by omega,by omega,by unfold q; omega,?_,?_⟩
  · intro i hi
    obtain ⟨hd,x,hx,hy⟩ := hF i hi
    exact ⟨hd,q+x,sq _ hx,by rw [Nat.add_assoc]; exact sq _ hy⟩
  · rintro _ ⟨x,hx,rfl⟩
    have := he _ hx
    change q+a ≤ q+x ∧ q+x ≤ q+b
    omega
  · rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ l
    change q+x < q+y at l
    change (q+y)-(q+x) ∈ T
    rw [show (q+y)-(q+x)=y-x by omega]
    exact hs x hx y hy (by omega)

/-- There is one fixed integer parameter. A test asks only for two
distinct hits on one translate of the chosen finite sample. -/
theorem characterize (A : Set ℕ) :
    HasBoundedGaps (D_A A) ↔ ∃ M : ℕ, 0 < M ∧ two A (tests M) := by
  constructor
  · rintro ⟨M,hm,h⟩
    exact ⟨M,hm,accepts A h⟩
  · rintro ⟨_,hm,h⟩
    exact succeeds hm A h
end
end Erdos332.Probe

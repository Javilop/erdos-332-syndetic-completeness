import ProbeSparse

/-! No countable disjunction of smaller sufficient tests can cover this class. -/
namespace Erdos332.Probe
open Set Erdos332.Patch
open scoped Classical
noncomputable section
set_option autoImplicit false

def sound (P : Set (Set ℕ)) := ∀ A, two A P → HasBoundedGaps (D_A A)

def less (M : ℕ) (P : Set (Set ℕ)) := ∀ F ∈ P, F.ncard < 2*M

def rejects (b : ℕ → ℕ) (P : Set (Set ℕ)) (S : Set ℕ) :=
  ∃ F ∈ P, ∀ x ∈ F, ∀ y ∈ F, x < y → y-x ∈ S ∧ b (y-x) < x

theorem single {M : ℕ} (b : ℕ → ℕ) (P : Set (Set ℕ))
    (hf : finiteTests P) (hs : sound P) (hb : less M P) (R : ℕ) :
    ∃ S : Set ℕ, ∃ U : ℕ, R < U ∧ (∀ s ∈ S, R+M < s ∧ s ≤ U) ∧
      ¬run M S ∧ rejects b P S := by
  have hh := (exactly P hf).mp hs _ (wide M R)
  obtain ⟨F,hF,h⟩ := (span_iff hf _).mpr hh b
  have tr : trapped (bands M R) F := fun _ hx _ hy hl => (h _ hx _ hy hl).1
  obtain ⟨B,hB⟩ := (hf _ hF).1.bddAbove
  refine ⟨distances F,R+B+1,by omega,?_,?_,F,hF,?_⟩
  · intro s hs
    have := above (length_in tr hs)
    obtain ⟨_,x,_,hy⟩ := hs
    have := hB hy
    omega
  · intro hy
    exact (not_lt.mpr (costly (hf _ hF).1 tr hy)) (hb F hF)
  · intro x hx y hy hl
    exact ⟨⟨by omega,x,hx,by rwa [show x+(y-x)=y by omega]⟩,(h _ hx _ hy hl).2⟩

def levels (u : ℕ → ℕ → ℕ) (M : ℕ) : ℕ → ℕ
  | 0 => M
  | n+1 => u n (levels u M n)

theorem glue {M : ℕ} {S : ℕ → Set ℕ} {p : ℕ → ℕ}
    (h0 : p 0 = M) (h : StrictMono p)
    (hs : ∀ n, ∀ d ∈ S n, p n+M < d ∧ d ≤ p (n+1)) (hr : ∀ n, ¬run M (S n)) :
    ¬run M {d : ℕ | d < M ∨ ∃ n, d ∈ S n} := by
  rintro ⟨d,hd,hh⟩
  have hm : 0 < M := by
    by_contra! hz
    exact hr 0 ⟨1,by omega,fun i hi => (by omega)⟩
  have hd0 : d < M ∨ ∃ n, d ∈ S n := by simpa using hh 0 hm
  rcases hd0 with hlt|⟨n,hn⟩
  · have hc : M < M ∨ ∃ n, M ∈ S n := by
      have := hh (M-d) (by omega)
      rwa [show d+(M-d)=M by omega] at this
    rcases hc with bad|⟨n,hn⟩
    · omega
    · have := hs n M hn
      omega
  have hnr := hs n d hn
  apply hr n
  refine ⟨d,hd,?_⟩
  intro i hi
  rcases hh i hi with hl|⟨k,hk⟩
  · have := h.monotone (Nat.zero_le n)
    omega
  have hkr := hs k (d+i) hk
  rcases lt_trichotomy n k with hnk|hnk|hnk
  · have := h.monotone (show n+1 ≤ k by omega)
    omega
  · rwa [hnk]
  · have := h.monotone (show k+1 ≤ n by omega)
    omega

/-- Every sufficient family limited to less than 2M points per sample
misses some sparse set of exact gap bound M, simultaneously for countably
many families. The failed tests need only demand two hits once. -/
theorem diagonalize (M : ℕ) (P : ℕ → Set (Set ℕ)) (hf : ∀ i, finiteTests (P i))
    (hs : ∀ i, sound (P i)) (hb : ∀ i, less M (P i)) :
    ∃ A : Set ℕ, BanachZero A ∧ bound M A ∧
      (∀ k < M, ¬bound k A) ∧ ∀ i, ¬two A (P i) := by
  obtain ⟨b,hb'⟩ := uniform
  choose S u hu ht hr he using fun i => single b (P i) (hf i) (hs i) (hb i)
  let p := levels u M
  have sm : StrictMono p := strictMono_nat_of_lt_succ (fun i => hu i (p i))
  let T := {d : ℕ | d < M ∨ ∃ i, d ∈ S i (p i)}
  have nr : ¬run M T := glue (p:=p) rfl sm
    (fun i => ht i (p i)) (fun i => hr i (p i))
  refine ⟨thin T,thin_zero _,no_run_bound nr,fun _ hk => least (fun _ _ h => Or.inl h) hk,?_⟩
  intro i hi
  obtain ⟨F,hF,h⟩ := he i (p i)
  obtain ⟨t,x,hx,y,hy,hl,h1,h2⟩ := hi F hF
  obtain ⟨hd,hh⟩ := h x hx y hy hl
  have := hb' T (y-x) (Or.inr ⟨i,hd⟩) (by omega) (t+x) h1
    (by rwa [show t+x+(y-x)=t+y by omega])
  omega
end
end Erdos332.Probe

import ProbeExact

/-! A thick set on which close lengths cannot share an endpoint. -/
namespace Erdos332.Probe
open Set Erdos332.Patch
open scoped Classical
noncomputable section
set_option autoImplicit false

def base (M R : ℕ) : ℕ → ℕ
  | 0 => R+M+1
  | n+1 => 4*(base M R n + n + M + 1)

def bands (M R : ℕ) := {x : ℕ | ∃ n, base M R n ≤ x ∧ x ≤ base M R n + n}

theorem big (M R n : ℕ) : R+M+n < base M R n := by
  induction n with
  | zero => simp [base]
  | succ n ih => rw [base]; omega

theorem jump {M R i j : ℕ} (h : i < j) :
    4*(base M R i + i + M + 1) ≤ base M R j := by
  have sm : StrictMono (base M R) := by
    apply strictMono_nat_of_lt_succ
    intro n
    rw [base]
    omega
  have := sm.monotone (show i+1 ≤ j by omega)
  rwa [base] at this

theorem wide (M R : ℕ) : thick (bands M R) := by
  intro n
  exact ⟨base M R n,fun x he he' => ⟨n,he.le,he'⟩⟩

theorem above {M R x : ℕ} (h : x ∈ bands M R) : R+M < x := by
  obtain ⟨i,hi,_⟩ := h
  have := big M R i
  omega

theorem no_sum {M R x y : ℕ} (hx : x ∈ bands M R) (hy : y ∈ bands M R)
    (hl : x < y+M) (hr : y < x+M) : x+y ∉ bands M R := by
  obtain ⟨i,hi,hi'⟩ := hx
  obtain ⟨j,hj,hj'⟩ := hy
  have he : i=j := by
    rcases lt_trichotomy i j with h|h|h
    · have := jump (M:=M) (R:=R) h
      omega
    · exact h
    · have := jump (M:=M) (R:=R) h
      omega
  subst j
  rintro ⟨k,hk,hk'⟩
  rcases lt_trichotomy i k with h|h|h
  · have := jump (M:=M) (R:=R) h
    omega
  · subst k
    have := big M R i
    omega
  · have := jump (M:=M) (R:=R) h
    omega

theorem far {M R : ℕ} {F : Set ℕ} (hf : trapped (bands M R) F)
    {x y : ℕ} (hx : x ∈ F) (hy : y ∈ F) (hl : x < y+M) (hr : y < x+M) : x = y := by
  rcases lt_trichotomy x y with h|h|h
  · have := above (hf _ hx _ hy h)
    omega
  · exact h
  · have := above (hf _ hy _ hx h)
    omega

theorem length_in {T F : Set ℕ} (ht : trapped T F) {d : ℕ} (h : d ∈ distances F) : d ∈ T := by
  obtain ⟨hd,x,hx,hy⟩ := h
  have hh := ht x hx (x+d) hy (by omega)
  rwa [Nat.add_sub_cancel_left] at hh

/-- All M edges witnessing a run have disjoint endpoints. -/
theorem costly {M R : ℕ} {F : Set ℕ} (hf : F.Finite)
    (ht : trapped (bands M R) F) (hr : run M (distances F)) : 2*M ≤ F.ncard := by
  obtain ⟨d,hd,h⟩ := hr
  choose! x hx hy using fun i hi => (h i hi).2
  have inc (i j : ℕ) (hi : i < M) (hj : j < M) (he : x i = x j) : i=j := by
    have := far ht (hy i hi) (hy j hj) (by omega) (by omega)
    omega
  have ends (i j : ℕ) (hi : i < M) (hj : j < M)
      (he : x i+(d+i) = x j+(d+j)) : i=j := by
    have := far ht (hx i hi) (hx j hj) (by omega) (by omega)
    omega
  have dis (i j : ℕ) (hi : i < M) (hj : j < M) : x i+(d+i) ≠ x j := by
    intro he
    have hn := no_sum (length_in ht (h i hi)) (length_in ht (h j hj)) (by omega) (by omega)
    apply hn
    have hc := ht (x i) (hx i hi) _ (hy j hj) (by omega)
    rwa [show x j+(d+j)-x i=(d+i)+(d+j) by omega] at hc
  let f (i : ℕ) := if i < M then x i else x (i-M)+(d+(i-M))
  have maps : ∀ i ∈ Iio (2*M), f i ∈ F := by
    intro i hi
    rw [mem_Iio] at hi
    unfold f
    split
    · exact hx _ (by omega)
    · exact hy _ (by omega)
  have inj : InjOn f (Iio (2*M)) := by
    intro i hi j hj he
    rw [mem_Iio] at hi hj
    unfold f at he
    split at he <;> split at he
    · exact inc i j (by omega) (by omega) he
    · exact (dis (j-M) i (by omega) (by omega) he.symm).elim
    · exact (dis (i-M) j (by omega) (by omega) he).elim
    · have := ends (i-M) (j-M) (by omega) (by omega) he
      omega
  have hb := ncard_le_ncard_of_injOn f maps inj hf
  rwa [← Finset.coe_Iio, ncard_coe_finset, Nat.card_Iio] at hb
end
end Erdos332.Probe

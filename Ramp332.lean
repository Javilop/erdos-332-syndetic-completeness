import Rise332

/-!
# A ramp with arbitrarily long holes in its full positive difference set

At each stage raise the current step to the next multiple of the
largest power of two permitted by the control function. After any fixed
power of two is affordable, all later steps are divisible by it.
-/

namespace Erdos332.Rise

open Set
open scoped Classical

def walk (u : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => walk u n + u n

@[simp] theorem walk_gap (u : ℕ → ℕ) (n : ℕ) : gap (walk u) n = u n := by
  simp [gap, walk]

theorem walk_mono {u : ℕ → ℕ} (h : ∀ i, 0 < u i) : StrictMono (walk u) := by
  apply strictMono_nat_of_lt_succ
  intro i
  rw [walk]
  exact Nat.lt_add_of_pos_right (h i)

def modulus (m : ℕ) : ℕ := 2 ^ Nat.log 2 m

lemma mod_pos (m : ℕ) : 0 < modulus m := Nat.pow_pos (by decide)

def ramp (f : ℕ → ℕ) (c : ℕ) : ℕ → ℕ
  | 0 => c
  | n+1 =>
      let y := ramp f c n
      modulus (f y) * (y / modulus (f y) + 1)

lemma ramp_mono (f : ℕ → ℕ) (c : ℕ) : StrictMono (ramp f c) := by
  apply strictMono_nat_of_lt_succ
  intro n
  exact Nat.lt_mul_div_succ (ramp f c n) (mod_pos _)

lemma ramp_law {f : ℕ → ℕ} (hf : Monotone f) {c : ℕ} (h : 0 < f c) (n : ℕ) :
    ramp f c (n+1) ≤ ramp f c n + f (ramp f c n) := by
  have hc : c ≤ ramp f c n := (ramp_mono f c).monotone (Nat.zero_le n)
  have he : modulus (f (ramp f c n)) ≤ f (ramp f c n) :=
    Nat.pow_log_le_self _ (h.trans_le (hf hc)).ne'
  rw [ramp]
  rw [Nat.mul_add, Nat.mul_one]
  exact Nat.add_le_add (Nat.mul_div_le _ _) he

def Unbounded (f : ℕ → ℕ) : Prop := ∀ M, ∃ n, M ≤ f n

lemma ramp_tail {f : ℕ → ℕ} (hf : Monotone f) (hu : Unbounded f) (c m : ℕ) :
    ∃ L, ∀ n ≥ L, 2^m ∣ ramp f c n := by
  obtain ⟨j,hj⟩ := hu (2^m)
  refine ⟨j+1, ?_⟩
  rintro (_|n) hn
  · omega
  · have h : 2^m ≤ f (ramp f c n) :=
      hj.trans (hf ((Nat.le_of_succ_le_succ hn).trans ((ramp_mono f c).id_le _)))
    have hd : 2^m ∣ modulus (f (ramp f c n)) :=
      Nat.pow_dvd_pow _ (Nat.le_log_of_pow_le (by decide : 1 < 2) h)
    exact hd.trans (Nat.dvd_mul_right _ _)

theorem walk_le (u : ℕ → ℕ) {i j : ℕ} (hij : i ≤ j) : walk u i ≤ walk u j := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ k _ ih =>
    rw [walk]
    omega

lemma walk_tail_div {u : ℕ → ℕ} {L R : ℕ} (h : ∀ k ≥ L, R ∣ u k) {i j : ℕ}
    (hi : L ≤ i) (hij : i ≤ j) : R ∣ walk u j - walk u i := by
  induction j, hij using Nat.le_induction with
  | base => simp
  | succ j hj ih =>
    have hle := walk_le u hj
    rw [walk, show walk u j + u j - walk u i = walk u j - walk u i + u j by omega]
    exact Nat.dvd_add ih (h j (hi.trans hj))

/-- Multiples of an arbitrarily large modulus on each sufficiently
late tail allow a forbidden window even for *all* earlier starts. -/
theorem ramp_holes {f : ℕ → ℕ} (hf : Monotone f) (hu : Unbounded f)
    {c : ℕ} (hc : 0 < c) (M : ℕ) :
    ∃ d : ℕ, ∀ i j : ℕ, i < j → d ≤ walk (ramp f c) j - walk (ramp f c) i →
      d + M < walk (ramp f c) j - walk (ramp f c) i := by
  let u := ramp f c
  let R := 2^(M+1)
  have hR : M+1 < R := Nat.lt_two_pow_self
  obtain ⟨L,hL⟩ := ramp_tail hf hu c (M+1)
  have hu' : StrictMono u := ramp_mono _ _
  have hpos : ∀ i, 0 < u i := fun i => hc.trans_le (hu'.monotone (Nat.zero_le i))
  have hb := walk_mono hpos
  let J := walk u L + R + M + 2
  let t := walk u J / R + 1
  have h1 : walk u J < R*t := Nat.lt_mul_div_succ _ (by omega)
  have h2 : R*t ≤ walk u J + R := by
    unfold t
    rw [Nat.mul_add, Nat.mul_one]
    exact Nat.add_le_add_right (Nat.mul_div_le _ _) _
  refine ⟨R*t + 1, fun i j hij hlow => ?_⟩
  change R*t+1 ≤ walk u j - walk u i at hlow
  change R*t+1+M < walk u j - walk u i
  by_cases hi : L ≤ i
  · have hdiv : R ∣ walk u j - walk u i := walk_tail_div hL hi hij.le
    obtain ⟨q,hq⟩ := hdiv
    have hlt : t < q := by
      by_contra ht
      have := Nat.mul_le_mul_left R (le_of_not_gt ht)
      omega
    have hstep := Nat.mul_le_mul_left R (show t+1 ≤ q from hlt)
    rw [Nat.mul_add, Nat.mul_one] at hstep
    omega
  · have hjs : J+1 ≤ j := hb.lt_iff_lt.mp (by omega : walk u J < walk u j)
    have hji := hb.monotone hjs
    rw [walk] at hji
    have hsi := hb.monotone (le_of_not_ge hi)
    have hbig : walk u L + R + M + 2 ≤ u J := hu'.id_le J
    omega

end Erdos332.Rise

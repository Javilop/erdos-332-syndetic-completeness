import Newton332
import Mathlib.Tactic.Choose

namespace Erdos332.Rise.Separation

open Set

def seq := copies (fun i => i+1)
def exampleSet := range seq

private lemma walk_tri (i : ℕ) : walk (fun j => j+1) i = tri i := by
  induction i with
  | zero => rfl
  | succ i ih => rw [walk,tri,ih,Nat.add_assoc]

lemma tri_number (i : ℕ) : 2*tri i = i*(i+1) := by
  induction i with
  | zero => rfl
  | succ i ih => rw [tri]; linarith

def edge (b : ℕ) := seq (tri b)

lemma block_eq (b t : ℕ) (ht : t ≤ b+1) : seq (tri b+t) = edge b + tri t := by
  unfold edge seq
  rw [copies_block _ b t ht, walk_tri]

lemma edge_succ (b : ℕ) : edge (b+1) = edge b + tri (b+1) := by
  change seq (tri (b+1)) = _
  rw [tri, Nat.add_assoc, block_eq _ _ le_rfl, tri, Nat.add_assoc (tri b)]

lemma edge_volume (b : ℕ) : 6*edge b = b*(b+1)*(b+2) := by
  induction b with
  | zero => rfl
  | succ b ih =>
    rw [edge_succ]
    linarith only [ih, tri_number (b+1)]

lemma edge_growth (b j : ℕ) : 6*edge b + j^3 ≤ 6*edge (b+j) := by
  rw [edge_volume,edge_volume]
  simp only [add_mul,mul_add]
  ring_nf
  omega

lemma edge_monotone : Monotone edge := by
  intro i j h
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
  have := edge_growth i k
  omega

def point (b t : ℕ) : ℤ := edge b + (tri t : ℤ)

lemma point_upper {b t : ℕ} (ht : t ≤ b) : point b t < edge (b+1) := by
  unfold point
  rw [edge_succ]
  have := tri_mono (show t < b+1 by omega)
  omega

lemma point_lower (b t : ℕ) : (edge b : ℤ) ≤ point b t := by unfold point;omega

lemma point_square (b t : ℕ) :
    (2*(t : ℤ)+1)^2 = 8*(point b t-edge b)+1 := by
  have ht : 2*(tri t : ℤ) = (t:ℤ)*(t+1) := by exact_mod_cast tri_number t
  unfold point
  linarith

def approximates (C d L : ℕ) (z : ℤ) : Prop :=
  ∀ i : ℕ, i ≤ L → ∃ a : ℕ, a ∈ exampleSet ∧ |(a : ℤ) - (z+i*d)| ≤ (C : ℤ)

structure Blocks (C d L : ℕ) (z : ℤ) where
  b : ℕ → ℕ
  t : ℕ → ℕ
  inside : ∀ i ≤ L, t i ≤ b i
  err : ∀ i : ℕ, i ≤ L → |point (b i) (t i) - (z+i*d)| ≤ (C : ℤ)

lemma decompose {C d L : ℕ} {z : ℤ} (h : approximates C d L z) :
    Nonempty (Blocks C d L z) := by
  have hr (i : ℕ) : ∃ b t : ℕ, i ≤ L → t ≤ b ∧ |point b t - (z+i*d)| ≤ (C : ℤ) := by
    by_cases hi : i ≤ L
    · obtain ⟨_,⟨j,rfl⟩,h₁⟩ := h i hi
      obtain ⟨b,t,ht,rfl⟩ := block_exists j
      refine ⟨b,t, fun _ => ⟨ht,?_⟩⟩
      change |(seq (tri b+t) : ℤ) - _| ≤ _ at h₁
      rw [block_eq b t (by omega), Nat.cast_add] at h₁
      exact h₁
    · exact ⟨0,0,fun h' => (hi h').elim⟩
  choose b t hb using hr
  exact ⟨⟨b,t,fun i hi => (hb i hi).1,fun i hi => (hb i hi).2⟩⟩

namespace Blocks

variable {C d L : ℕ} {z : ℤ} (P : Blocks C d L z)

lemma ordered (hd : 2*C < d) {i j : ℕ} (hij : i ≤ j) (hj : j ≤ L) : P.b i ≤ P.b j := by
  rcases hij.eq_or_lt with rfl|hij
  · exact le_rfl
  by_contra hb
  have he := edge_monotone (show P.b j+1 ≤ P.b i by omega)
  have hl := point_lower (P.b i) (P.t i)
  have hu := point_upper (P.inside j hj)
  have h₁ := (abs_le.mp (P.err i (by omega))).2
  have h₂ := (abs_le.mp (P.err j hj)).1
  have hm := mul_le_mul_of_nonneg_right (show (i:ℤ)+1 ≤ j by omega) (Int.natCast_nonneg d)
  rw [add_mul, one_mul] at hm
  omega

lemma cross (hd : 2*C < d) {n : ℕ} (hn : 1 ≤ n) (he : 8000*C ≤ n)
    (hi : n ≤ d) (hu : 8000000*d ≤ n^5) {i : ℕ} (hl : i+6*n ≤ L) :
    P.b i < P.b (i+6*n) := by
  by_contra hb
  let x := fun j => 2*(P.t (i+j) : ℤ)+1
  let r := 8*(z+(i:ℤ)*d - edge (P.b i))+1
  apply near_square (x := x) (D := 8*d) (E := 8*C) (C := r) hn
    (by omega) (by omega) (by rw [← mul_assoc];exact_mod_cast hu)
    (fun j _ => by unfold x;omega)
  intro j hj
  have h₁ := P.ordered hd (show i ≤ i+j by omega) (by omega)
  have h₂ := P.ordered hd (show i+j ≤ i+6*n by omega) hl
  have heq : P.b (i+j) = P.b i := by omega
  have hm := P.err (i+j) (by omega)
  rw [heq,Nat.cast_add] at hm
  obtain ⟨h₃,h₄⟩ := abs_le.mp hm
  unfold x r
  rw [point_square (P.b i) (P.t (i+j)), abs_le]
  constructor <;> linarith only [h₃,h₄]

end Blocks
end Erdos332.Rise.Separation

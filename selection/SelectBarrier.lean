import SelectLoss

/-! Any continuously selected countable family of lists on the good
domain misses a sparse perturbation. The same positive and negative inputs
work for all choices of quotas, tolerances and allowed shifts. -/
namespace Erdos332.Quota.Select
open scoped Classical
set_option autoImplicit false

def row (e L : ℕ → ℕ) (S : ℕ → Set ℕ) (b : ℕ) (A : Set ℕ) : Prop :=
  ∀ k : ℕ, 0 < k → ∃ N, ∀ n ≥ N, ∃ t ∈ S n,
    k * L n ≤ k * reading e A b t n + n

theorem row_transfer {e L : ℕ → ℕ} {S : ℕ → Set ℕ} {b : ℕ} {B X : Set ℕ}
    (hx : negligible e X) (ha : row e L S b (B ∪ X)) : row e L S b B := by
  intro k hk
  obtain ⟨N,hN⟩ := ha (2*k) (by omega)
  obtain ⟨M,hM⟩ := hx b (2*k)
  refine ⟨N+M,fun n hn => ?_⟩
  obtain ⟨t,ht,hu⟩ := hN n (by omega)
  have he := Nat.mul_le_mul_left (2*k) (reading_union e B X b t n)
  have hm := hM n (by omega) t
  exact ⟨t,ht,by nlinarith only [he,hm,hu]⟩

theorem row_fixed (e L : ℕ → ℕ) (A : Set ℕ) :
    row e L (fun _ => {0}) 0 A ↔ meets e L A := by
  constructor
  · intro h k hk
    obtain ⟨N,hN⟩ := h k hk
    refine ⟨N,fun n hn => ?_⟩
    obtain ⟨t,(rfl : t = 0),ht⟩ := hN n hn
    unfold reading at ht
    rwa [exact_zero] at ht
  intro h k hk
  obtain ⟨N,hN⟩ := h k hk
  refine ⟨N,fun n hn => ⟨0,rfl,?_⟩⟩
  unfold reading
  rw [exact_zero]
  exact hN _ hn

def ordered (E : Menu) : Prop := ∀ i A, Good A → StrictMono (E i A)

def indistinguishable (E : Menu) (A B : Set ℕ) : Prop :=
  ∀ i L S b, row (E i A) L S b A → row (E i A) L S b B

theorem counter_input (E : Menu) (h : localOnGood E) (he : ordered E) :
    ∃ A B : Set ℕ, B ⊆ A ∧ D_A A = Set.univ ∧ D_A B = {0} ∧
      Good A ∧ ¬Good B ∧ (∀ i, negligible (E i A) (A \ B)) ∧ indistinguishable E A B := by
  refine ⟨full h,pale h,fun _ hx => Or.inl hx,full_d h,pale_d h,full_good h,pale_bad h,?_,?_⟩
  · intro i b k
    obtain ⟨N,hN⟩ := invisible h i (he i _ (full_good h)) b k
    refine ⟨N,fun n hn t => le_trans (Nat.mul_le_mul_left k ?_) (hN n hn t)⟩
    unfold reading hits
    apply Finset.card_le_card
    intro j hj
    obtain ⟨hj',hx⟩ := Finset.mem_filter.mp hj
    obtain ⟨x,⟨hx1,hx2⟩,hl,hr⟩ := hx
    exact Finset.mem_filter.mpr ⟨hj',x,Or.resolve_left hx1 hx2,hl,hr⟩
  intro i L S b hr
  exact row_transfer (invisible h i (he i _ (full_good h))) hr

/-- An applicant can use as many rows as desired. A negative input
passing every row passed by the applicant defeats any such system. -/
def covers (E : Menu) : Prop :=
  ∀ A, Good A → ∀ B, indistinguishable E A B → Good B

theorem no_continuous (E : Menu) (h : localOnGood E) (he : ordered E) :
    ¬covers E := by
  obtain ⟨A,B,_,_,_,ha,hb,_,h1⟩ := counter_input E h he
  exact fun hc => hb (hc A ha B h1)

noncomputable def selectorMenu (g : ℕ → ℕ) : Menu := fun _ A => sample g A

theorem one_limit (g : ℕ → ℕ) : covers (selectorMenu g) := by
  intro A ha B hh
  have hi := infinite_of_gap ha
  have hp := (exact_rule g hi (by decide : 0 < 2)).mpr ha
  apply sufficient (sample_mono g A) hp
  exact (row_fixed _ _ _).mp (hh 0 (quota 2) (fun _ => {0}) 0
    ((row_fixed _ _ _).mpr (quota_on_sample g hi (by decide : 0 < 2))))

theorem discontinuous (g : ℕ → ℕ) : ¬localOnGood (selectorMenu g) := by
  exact fun h => no_continuous _ h (fun _ A _ => sample_mono g A) (one_limit g)

end Erdos332.Quota.Select

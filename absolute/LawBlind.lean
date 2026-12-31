import LawPairs

/-! No family of fixed, monotone finite observations can cover even
the sparse inputs with every integer recurring. The rule index already
allows countably many observers and thresholds. -/
namespace Erdos332.Quota.Law
set_option autoImplicit false

variable {R : Rule} {P : Set ℕ}

theorem finite_plus (h : P.Finite) (x d : ℕ) : (plus P x d).Finite := by
  apply (h.union (Set.finite_singleton x |>.union (Set.finite_singleton (x+d)))).subset
  exact fun _ hh => hh

theorem finite_readings (hl : localRule R) (K N : ℕ) :
    ∃ U, ∀ p < K, ∀ n < N, ∀ A B, (∀ x < U, x ∈ A ↔ x ∈ B) → (R p n A ↔ R p n B) := by
  choose len h using hl
  obtain ⟨U,hU⟩ := (((Set.finite_Iic K).prod (Set.finite_Iic N)).image
      (fun x => len x.1 x.2)).bddAbove
  refine ⟨U,?_⟩
  intro p hp n hn A B he
  have hh : len p n ≤ U := hU ⟨(p,n),⟨hp.le,hn.le⟩,rfl⟩
  exact h p n A B fun x hx => he x (lt_of_lt_of_le hx hh)

def safePair (R : Rule) (P : Set ℕ) (k d x C : ℕ) : Prop :=
  ∀ p < k, ∀ n, R p n (plus P x d) → n < C ∧ R p n P

theorem new_pair (hm : upward R) (hl : localRule R) (hs : reliable R)
    (hf : P.Finite) (k d M : ℕ) : ∃ x ≥ M, ∃ C, safePair R P k d x C := by
  obtain ⟨C,hC⟩ := late_batch hm hs hf d k
  obtain ⟨U,hU⟩ := finite_readings hl k C
  let x := M+C+U
  refine ⟨x,by unfold x;omega,C,?_⟩
  intro p hp n hn
  have hn' : n < C := lt_of_not_ge (fun h => hC n h p hp x (by unfold x;omega) hn)
  refine ⟨hn',(hU p hp n hn' _ _ ?_).mp hn⟩
  intro y hy
  exact ⟨fun h => Or.resolve_right h (by unfold x;omega),fun h => Or.inl h⟩

abbrev Seed := {P : Set ℕ // P.Finite}
def ladder (X : ℕ → Seed) : Set ℕ := {x | ∃ i, x ∈ (X i).val}

theorem union_local (hl : localRule R) (X : ℕ → Seed) (hg : Monotone X)
    {p n : ℕ} (h : R p n (ladder X)) (K : ℕ) :
    ∃ j ≥ K, R p n (X j).val := by
  classical
  obtain ⟨U,hU⟩ := hl p n
  have ht (x : ℕ) : ∃ i, ∀ j ≥ i, x ∈ ladder X ↔ x ∈ (X j).val := by
    by_cases hh : x ∈ ladder X
    · obtain ⟨i,hi⟩ := hh
      exact ⟨i,fun j hj => ⟨fun _ => (show (X i).val ⊆ (X j).val from hg hj) hi,
        fun h' => ⟨j,h'⟩⟩⟩
    exact ⟨0,fun j _ => ⟨fun h' => (hh h').elim,fun h' => ⟨j,h'⟩⟩⟩
  obtain ⟨C,hC⟩ := compact_nat _ ht U
  exact ⟨C+K,by omega,(hU _ _ (hC (C+K) (by omega))).mp h⟩

def stepper (X : ℕ → Seed) (x : ℕ → ℕ) : Prop :=
  ∀ i, (X (i+1)).val = plus (X i).val (x i) (left i + 1)

theorem ladder_full {X : ℕ → Seed} {x : ℕ → ℕ} (hs : stepper X x) (hx : ∀ i, i ≤ x i) :
    D_A (ladder X) = Set.univ := by
  have hpos (d : ℕ) (hd : 0 < d) : (d : ℤ) ∈ D_A (ladder X) := by
    apply (mem_iff _ _).mpr
    intro N
    let i := Nat.pair (d-1) N
    have hu := le_trans (show N ≤ i from Nat.right_le_pair _ _) (hx i)
    have he : left i + 1 = d := by unfold i;rw [(digits ..).1];omega
    refine ⟨x i+d,x i,⟨i+1,?_⟩,⟨i+1,?_⟩,by omega,hu,by omega⟩
    · rw [hs i,he]
      exact Or.inr (Or.inr rfl)
    rw [hs i]
    exact Or.inr (Or.inl rfl)
  apply Set.eq_univ_of_forall
  intro z
  rcases lt_trichotomy z 0 with hz|hz|hz
  · have hh := symmetry _ (hpos (-z).toNat (by omega))
    rwa [show -(((-z).toNat : ℤ)) = z by omega] at hh
  · rw [hz]
    exact width_zero (hpos 1 (by decide))
  have hh := hpos z.toNat (by omega)
  rwa [show (z.toNat : ℤ) = z by omega] at hh

theorem no_fixed (hm : upward R) (hl : localRule R) (hs : reliable R) (g : ℕ → ℕ) :
    ∃ A : Set ℕ, D_A A = Set.univ ∧ (∀ p, ∃ C, ∀ n ≥ C, ¬R p n A) ∧
      ∃ (X : ℕ → Seed) (x : ℕ → ℕ), A = ladder X ∧ stepper X x ∧
        ∀ i, i+g i ≤ x i := by
  choose atSite bound fromDate h using fun (i : ℕ) (P : Seed) =>
    new_pair hm hl hs P.property (i+1) (left i+1) (i+g i)
  let X : ℕ → Seed := Nat.rec ⟨∅,Set.finite_empty⟩ (fun i P =>
    ⟨plus P.val (atSite i P) (left i+1),finite_plus P.property _ _⟩)
  let x (i : ℕ) := atSite i (X i)
  have he : stepper X x := fun _ => rfl
  have hg : Monotone X := monotone_nat_of_le_succ (fun i =>
    (show (X i).val ⊆ (X (i+1)).val from fun _ hu => Or.inl hu))
  have hb (i : ℕ) : i + g i ≤ x i := bound _ _
  refine ⟨ladder X,ladder_full he (fun i => (Nat.le_add_right _ _).trans (hb i)),?_,
    X,x,rfl,he,hb⟩
  intro p
  let C := fromDate p (X p)
  refine ⟨C,?_⟩
  intro n hn hr
  obtain ⟨j,hj,hj'⟩ := union_local hl X hg hr (p+1)
  have step (i : ℕ) (hi : p ≤ i) (hh : R p n (X (i+1)).val) :
      n < fromDate i (X i) ∧ R p n (X i).val :=
    h i (X i) p (by omega) n hh
  have bad (i : ℕ) (hi : p+1 ≤ i) : ¬R p n (X i).val := by
    induction i,hi using Nat.le_induction with
    | base => exact fun hh => (not_lt_of_ge hn) (step p le_rfl hh).1
    | succ i h1 ih => exact fun hh => ih (step i (by omega) hh).2
  exact bad j hj hj'

end Erdos332.Quota.Law

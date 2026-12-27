import SelectBase332

/-! # Isolated inputs used in the two lower bounds -/

noncomputable section
namespace Erdos332.Select
open Set Staircase Anticipation
open scoped Classical
set_option autoImplicit false

namespace Slots

def width (L i : ℕ) := L+1+(Nat.unpair i).1
def atPair (u : ℕ → ℕ) (L i a : ℕ) : Prop := a = u i ∨ a = u i + width L i
def tape (u : ℕ → ℕ) (L : ℕ) : Tape := fun n => decide (∃ i, atPair u L i n)
def Apart (u : ℕ → ℕ) (L : ℕ) : Prop := ∀ i, u i + 2*L + 3*i + 2 ≤ u (i+1)

variable {u : ℕ → ℕ} {L i j a b : ℕ}

theorem mem (u : ℕ → ℕ) (L a : ℕ) :
    a ∈ ones (tape u L) ↔ ∃ i, atPair u L i a := by simp [tape,ones]

theorem width_bounds (L i : ℕ) : L < width L i ∧ width L i ≤ L+1+i :=
  ⟨by unfold width; omega,Nat.add_le_add_left (Nat.unpair_left_le _) _⟩

theorem mono (hu : Apart u L) : StrictMono u := by
  apply strictMono_nat_of_lt_succ
  intro i
  have := hu i
  omega

theorem separate (hu : Apart u L) (hij : i < j)
    (ha : atPair u L i a) (hb : atPair u L j b) : a+L+i < b := by
  have := (mono hu).monotone (show i+1 ≤ j from hij)
  have := hu i
  have := width_bounds L i
  unfold atPair at *
  omega

theorem apart_bits (hu : Apart u L)
    (ha : a ∈ ones (tape u L)) (hb : b ∈ ones (tape u L)) (hab : a < b) : a+L < b := by
  obtain ⟨i,hi⟩ := (mem _ _ _).mp ha
  obtain ⟨j,hj⟩ := (mem _ _ _).mp hb
  rcases lt_trichotomy i j with hij|rfl|hji
  · have := separate hu hij hi hj
    omega
  · have := width_bounds L i
    unfold atPair at hi hj
    omega
  · have := separate hu hji hj hi
    omega

theorem cofinite (hu : Apart u L) (z : ℤ) (hz : L < z.natAbs) :
    z ∈ D_A (ones (tape u L)) := by
  apply (mem_iff _ _).mpr
  intro N
  let i := Nat.pair (z.natAbs-(L+1)) N
  have hi : N ≤ i := Nat.right_le_pair _ _
  have hw : width L i = z.natAbs := by
    simp [width,i,Nat.add_sub_of_le hz]
  have hl := hi.trans ((mono hu).id_le i)
  have hx : u i ∈ ones (tape u L) := (mem _ _ _).mpr ⟨i,Or.inl rfl⟩
  have hy : u i + width L i ∈ ones (tape u L) := (mem _ _ _).mpr ⟨i,Or.inr rfl⟩
  by_cases hs : 0 < z
  · exact ⟨_,_,hy,hx,by omega,hl,by omega⟩
  · exact ⟨_,_,hx,hy,hl,by omega,by omega⟩

theorem all (hu : Apart u 0) : D_A (ones (tape u 0)) = univ := by
  apply eq_univ_of_forall
  intro d
  by_cases hd : d = 0
  · subst d
    exact zero_mem (cofinite hu 1 (by decide))
  · exact cofinite hu d (Int.natAbs_pos.mpr hd)

/-- Any finite prefix can be followed by a cofinite-difference tail
forming no new short pairs, even across the join. -/
theorem extend (a : Tape) (N L : ℕ) :
    ∃ b : Tape, agree N a b ∧ Cofrequent (ones b) ∧
      ∀ p q : ℕ, p ∈ ones b → q ∈ ones b → p < q → N ≤ q → p+L < q := by
  let f : ℕ → ℕ := Nat.rec (N+L) (fun i r => r+2*L+3*i+2)
  have hf : Apart f L := fun i => le_rfl
  let t := tape f L
  let b : Tape := fun n => if n < N then a n else t n
  have he (n : ℕ) (hn : N ≤ n) : n ∈ ones b ↔ n ∈ ones t := by
    simp [b,ones,hn.not_gt]
  refine ⟨b,fun n hn => by simp [b,hn],⟨L,fun z hz => ?_⟩,?_⟩
  · apply (mem_iff _ _).mpr
    intro M
    obtain ⟨p,q,hp,hq,h₁,h₂,h⟩ := (mem_iff _ _).mp (cofinite hf z hz) (M+N)
    exact ⟨p,q,(he p (by omega)).mpr hp,(he q (by omega)).mpr hq,by omega,by omega,h⟩
  · intro p q hp hq hpq hn
    have hq' := (he q hn).mp hq
    by_cases h : N ≤ p
    · exact apart_bits hf ((he p h).mp hp) hq' hpq
    · obtain ⟨i,hi⟩ := (mem f L q).mp hq'
      have hl : N+L ≤ f i := (mono hf).monotone (Nat.zero_le i)
      unfold atPair at hi
      omega

theorem sparse {h g : ℕ → ℕ} {K : ℕ} (hs : Spacing h g K u) :
    BanachZero (ones (tape u 0)) ∧ tape u 0 ∈ budget g := by
  have hu : Apart u 0 := by intro i; have := hs.gap i; omega
  have two : ∀ i, ∃ x y, ∀ n, atPair u 0 i n → n = x ∨ n = y :=
    fun i => ⟨u i,u i+width 0 i,fun _ hn => hn⟩
  have every (a : ℕ) (ha : a ∈ ones (tape u 0)) := (mem _ _ _).mp ha
  constructor
  · refine SlotBounds.zero_density two ?_ every
    intro i j a b hij hj hi
    exact Or.inl (by have := separate hu hij hi hj; omega)
  · intro N
    refine SlotBounds.count (X := ones (tape u 0) ∩ Iic N) two
      (fun a ha => every a ha.1) (fun i _ => i) (g N) ?_
      (fun _ _ _ _ _ _ _ _ e => e)
    intro a ha i hi
    have h₁ : a ≤ N := ha.2
    unfold atPair at hi
    exact hs.count i N (by omega)

end Slots

end Erdos332.Select

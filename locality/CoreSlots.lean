import ProbePublic

/-! Exact distance realizations inside the ternary catalogue. -/
namespace Erdos332.Probe
open Set Erdos332.Patch
open scoped Classical
noncomputable section
set_option autoImplicit false

def roomy (T : Set ℕ) := ∀ n : ℕ, ∃ k ≥ n, ∀ d ∈ T, d+n < 3^k ∨ 3^k+n < d

theorem finite_room {T : Set ℕ} (ht : T.Finite) : roomy T := by
  obtain ⟨B,hB⟩ := ht.bddAbove
  intro n
  have large : B+n < 3^(B+n) := Nat.lt_pow_self (by decide : 1 < 3)
  refine ⟨B+n,by omega,fun d hd => Or.inl ?_⟩
  have : d ≤ B := hB hd
  omega

def slotGood (T : Set ℕ) (d R a : ℕ) :=
  R < a ∧ a ∈ C ∧ a+d ∈ C ∧
  ∀ x ≤ R, a-x ∉ T ∧ a+d-x ∉ T

theorem slot_exists {T : Set ℕ} (ht : roomy T) (d R : ℕ) : ∃ a : ℕ, slotGood T d R a := by
  obtain ⟨l,x,hx,hy⟩ := pair_digit d
  let n := R+l+x+d
  obtain ⟨k,hk,h⟩ := ht n
  have big : k < 3^k := Nat.lt_pow_self (by decide : 1 < 3)
  have dig : ∀ y ∈ fan 0 l, 3^k+y ∈ C := by
    intro y hy'
    rw [C_eq]
    exact ⟨k+1,y,fan_expand hy' (by unfold n at *; omega),Or.inr ⟨Nat.zero_le _,rfl⟩⟩
  refine ⟨3^k+x,by unfold n at *; omega,dig _ hx,by rw [Nat.add_assoc]; exact dig _ hy,?_⟩
  intro y hyr
  constructor <;> intro bad <;> have he := h _ bad <;> unfold n at * <;> omega

def stride (i : ℕ) := (Nat.unpair i).1+1

def cuts (a : ℕ → ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => a (stride i) (cuts a i) + stride i

theorem build_slots {T : Set ℕ} (ht : roomy T) :
    ∃ b p : ℕ → ℕ, StrictMono p ∧ (∀ i, p (i+1) = b i + stride i) ∧
      ∀ i, slotGood T (stride i) (p i) (b i) := by
  choose a ha using slot_exists ht
  let b := fun i => a (stride i) (cuts a i)
  have hp : ∀ i, cuts a (i+1) = b i + stride i := fun i => rfl
  refine ⟨b,cuts a,strictMono_nat_of_lt_succ ?_,hp,fun i => ha _ _⟩
  intro i
  rw [hp]
  exact lt_of_lt_of_le (ha (stride i) (cuts a i)).1 (Nat.le_add_right _ _)

def plant (T : Set ℕ) (b : ℕ → ℕ) :=
  {x | ∃ i, stride i ∉ T ∧ (x = b i ∨ x = b i + stride i)}

theorem exact_slots {T : Set ℕ} (ht : roomy T) :
    ∃ A ⊆ C, (∀ d ∈ distances A, d ∉ T) ∧
      ∀ d : ℕ, 0 < d → d ∉ T → (d:ℤ) ∈ D_A A := by
  obtain ⟨b,p,hp,he,h⟩ := build_slots ht
  refine ⟨plant T b,?_,?_,?_⟩
  · rintro x ⟨i,_,rfl|rfl⟩
    · exact (h i).2.1
    · exact (h i).2.2.1
  · rintro d ⟨hd,x,⟨i,hi,hx⟩,j,hj,hy⟩
    have xi := (h i).1
    have xj := (h j).1
    rcases lt_trichotomy i j with hij|hij|hij
    · have hle : x ≤ p j := by
        have := hp.monotone (show i+1 ≤ j by omega)
        rw [he] at this
        omega
      obtain ⟨h1,h2⟩ := (h j).2.2.2 x hle
      rcases hy with hy|hy
      · rwa [show b j-x=d by omega] at h1
      · rwa [show b j+stride j-x=d by omega] at h2
    · subst j
      rwa [show stride i = d by omega] at hi
    · have := hp.monotone (show j+1 ≤ i by omega)
      rw [he] at this
      omega
  · intro d hd hn
    apply (mem_iff _ _).mpr
    intro N
    let i := Nat.pair (d-1) N
    have hi : stride i = d := by simp [stride,i]; omega
    have hl : N ≤ i := Nat.right_le_pair _ _
    have hs : stride i ∉ T := by rwa [hi]
    have hearly : i ≤ p i := hp.id_le i
    have hstart := (h i).1
    exact ⟨b i+stride i,b i,⟨i,hs,Or.inr rfl⟩,⟨i,hs,Or.inl rfl⟩,by omega,by omega,by omega⟩

end
end Erdos332.Probe

import ProbeExact
import PatchSparse

/-! All tests can be restricted to one fixed 3-AP-free, zero-density set. -/
namespace Erdos332.Probe
open Set Erdos332.Patch
open scoped Classical
noncomputable section
set_option autoImplicit false

def digitTests (M : ℕ) := {F | F ∈ tests M ∧ F ⊆ ternary}

theorem pair_digit (d : ℕ) : ∃ n x : ℕ, x ∈ fan 0 n ∧ x+d ∈ fan 0 n := by
  let n := 2*d
  have hn : (n:ℤ) < (3:ℤ)^n := by
    exact_mod_cast (Nat.lt_pow_self (n := n) (by decide : 1 < 3))
  obtain ⟨a,ha,b,hb,he⟩ := realize (Nat.zero_le n) d (by simp)
    (by omega) (by unfold n at *; omega)
  exact ⟨n,b,hb,by rwa [show b+d=a by omega]⟩

theorem jump_digits {T : Set ℕ} (ht : thick T) (m : ℕ) :
    ∃ n ≥ m, ∃ a ∈ fan m n, ∃ b ∈ fan m n,
    ∀ x ∈ fan 0 m, ∀ y ∈ fan 0 m, b+x < a+y ∧ (a+y)-(b+x) ∈ T := by
  let Q : ℕ := 3^m
  have hp : 0 < Q := Nat.pow_pos (by decide)
  obtain ⟨t,h⟩ := ht (4*Q)
  let w := t+2*Q
  let v := w-w%Q
  have hv : t+Q < v ∧ v ≤ t+2*Q := by
    have := Nat.mod_lt w hp
    unfold v w at *
    omega
  have hd : (3:ℤ)^m ∣ (v:ℤ) := by
    have hh : Q ∣ v := by
      have := Nat.mod_add_div w Q
      exact ⟨w/Q,by unfold v; omega⟩
    unfold Q at hh
    exact_mod_cast hh
  let n := m+2*v
  have hmn : m ≤ n := by unfold n; omega
  have hn : (n:ℤ) < (3:ℤ)^n := by
    exact_mod_cast (Nat.lt_pow_self (n := n) (by decide : 1 < 3))
  obtain ⟨a,ha,b,hb,he⟩ := realize hmn v hd (by omega) (by unfold n at *; omega)
  refine ⟨n,hmn,a,ha,b,hb,?_⟩
  intro x hx y hy
  have h1 : 2*x<Q := shortFan hx
  have h2 : 2*y<Q := shortFan hy
  exact ⟨by omega,h _ (by omega) (by omega)⟩

theorem together_digits {T F G : Set ℕ} (ht : thick T)
    {m : ℕ} (hf : F ⊆ fan 0 m) (hg : G ⊆ fan 0 m)
    (tF : trapped T F) (tG : trapped T G) :
    ∃ n : ℕ, ∃ W ⊆ fan 0 n, trapped T W ∧ W.ncard ≤ F.ncard+G.ncard ∧
      distances F ⊆ distances W ∧ distances G ⊆ distances W := by
  obtain ⟨n,hmn,a,ha,b,hb,h⟩ := jump_digits ht m
  have add {p x : ℕ} (hp : p ∈ fan m n) (hx : x ∈ fan 0 m) : p+x ∈ fan 0 n := by
    apply (splitFan hmn _).mpr
    exact ⟨p,by simpa using hp,x,hx,rfl⟩
  let W := shift b F ∪ shift a G
  refine ⟨n,W,?_,?_,?_,?_,?_⟩
  · rintro _ (⟨x,hx,rfl⟩|⟨x,hx,rfl⟩)
    · exact add hb (hf hx)
    · exact add ha (hg hx)
  · rintro _ (⟨x,hx,rfl⟩|⟨x,hx,rfl⟩) _ (⟨y,hy,rfl⟩|⟨y,hy,rfl⟩) l
    · change b+y-(b+x) ∈ T
      rw [Nat.add_sub_add_left]
      exact tF _ hx _ hy (Nat.lt_of_add_lt_add_left l)
    · exact (h x (hf hx) y (hg hy)).2
    · exact (not_lt.mpr (h y (hf hy) x (hg hx)).1.le l).elim
    · change a+y-(a+x) ∈ T
      rw [Nat.add_sub_add_left]
      exact tG _ hx _ hy (Nat.lt_of_add_lt_add_left l)
  · have := ncard_union_le (shift b F) (shift a G)
    rwa [shift_size, shift_size] at this
  · rintro d ⟨hd,x,hx,hy⟩
    exact ⟨hd,b+x,Or.inl ⟨_,hx,rfl⟩,Or.inl ⟨_,hy,(Nat.add_assoc _ _ _).symm⟩⟩
  · rintro d ⟨hd,x,hx,hy⟩
    exact ⟨hd,a+x,Or.inr ⟨_,hx,rfl⟩,Or.inr ⟨_,hy,(Nat.add_assoc _ _ _).symm⟩⟩

theorem digit_grow {T : Set ℕ} (ht : thick T) (d : ℕ) (hd : 0 < d)
    (M : ℕ) (h : ∀ i < M, d+i ∈ T) :
    ∃ n : ℕ, ∃ F ⊆ fan 0 n, F.ncard ≤ 2*M ∧ trapped T F ∧
      ∀ i < M, d+i ∈ distances F := by
  induction M with
  | zero => exact ⟨0,∅,empty_subset _,by simp,by simp [trapped],by simp⟩
  | succ M ih =>
    obtain ⟨k,F,hF,hb,tF,hw⟩ := ih (fun i hi => h i (by omega))
    obtain ⟨l,x,hx,hy⟩ := pair_digit (d+M)
    let G : Set ℕ := {x,x+(d+M)}
    have hg : G ⊆ fan 0 l := by
      exact insert_subset hx (singleton_subset_iff.mpr hy)
    have tG : trapped T G := by
      intro a ha b hb' he
      simp only [G, mem_insert_iff, mem_singleton_iff] at ha hb'
      rw [show b-a=d+M by omega]
      exact h M (by omega)
    have hgc : G.ncard ≤ 2 := by
      simpa using ncard_insert_le x ({x+(d+M)} : Set ℕ)
    have hf' : F ⊆ fan 0 (max k l) := fun _ hz => fan_expand (hF hz) (le_max_left _ _)
    have hg' : G ⊆ fan 0 (max k l) := fun _ hz => fan_expand (hg hz) (le_max_right _ _)
    obtain ⟨n,W,hW,tW,hwc,h1,h2⟩ := together_digits ht hf' hg' tF tG
    refine ⟨n,W,hW,by omega,tW,?_⟩
    intro i hi
    by_cases he : i=M
    · subst i
      exact h2 ⟨by omega,x,by simp [G],by simp [G]⟩
    exact h1 (hw i (by omega))

theorem digit_finite {M : ℕ} (hm : 0 < M) : finiteTests (digitTests M) :=
  fun _ h => small_test hm _ h.1

theorem digit_accepts {M : ℕ} (A : Set ℕ) (h : bound M A) : two A (digitTests M) :=
  fun F hf => accepts A h F hf.1

theorem digit_succeeds {M : ℕ} (hm : 0 < M) :
    ∀ A : Set ℕ, two A (digitTests M) → HasBoundedGaps (D_A A) := by
  apply (exactly (digitTests M) (digit_finite hm)).mpr
  intro T ht
  obtain ⟨t,h⟩ := ht M
  obtain ⟨k,F,hs',hb,hs,hF⟩ := digit_grow ht (t+1) (by omega) M
    (fun i hi => h _ (by omega) (by omega))
  have hf := (fan_finite 0 k).subset hs'
  obtain ⟨a,ha,b,hb',hlab,he⟩ := endpoints hf
    ((small_test hm F ⟨hf,hb,t+1,by omega,hF⟩).2)
  refine ⟨b-a,?_⟩
  intro N
  let n := k+N
  let q := 3^n
  have large : n < q := Nat.lt_pow_self (by decide : 1 < 3)
  have sq : ∀ x ∈ F, q+x ∈ shift q F := fun _ hx => ⟨_,hx,rfl⟩
  have digs : shift q F ⊆ ternary := by
    rintro _ ⟨x,hx,rfl⟩
    refine ⟨n+1,x,?_,Or.inr ⟨Nat.zero_le _,rfl⟩⟩
    exact fan_expand (hs' hx) (by unfold n; omega)
  refine ⟨shift q F,⟨⟨hf.image _,by rwa [shift_size],t+1,by omega,?_⟩,digs⟩,q+a,sq a ha,q+b,
    sq b hb',by omega,by omega,by unfold n at *; omega,?_,?_⟩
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

/-- Necessary and sufficient on arbitrary sets, using only
zero-one ternary samples. -/
theorem digit_iff (A : Set ℕ) :
    HasBoundedGaps (D_A A) ↔ ∃ M : ℕ, 0 < M ∧ two A (digitTests M) := by
  constructor
  · rintro ⟨M,hm,h⟩
    exact ⟨M,hm,digit_accepts A h⟩
  · rintro ⟨_,hm,h⟩
    exact digit_succeeds hm A h
end
end Erdos332.Probe

import Results

/-!
A finite patch is cut from a block in the characteristic word of A.
The look-ahead after its last point only serves to keep short boundary
pairs. The initial block is skipped. No recurrence assumption is made.
-/

namespace Erdos332.Patch
open Set
open scoped Classical
noncomputable section
set_option autoImplicit false

def B (n : ℕ) := 3^(n+1)
def L (n : ℕ) := 3^n

theorem size (n : ℕ) : B n = 3 * L n := by
  unfold B L
  rw [pow_succ, Nat.mul_comm]

theorem grow (n : ℕ) : n < L n := Nat.lt_pow_self (by decide)

theorem pos (n : ℕ) : 0 < B n := Nat.pow_pos (by decide)

def patch (A : Set ℕ) (n j : ℕ) : Set ℕ :=
  {u | B n*j + u ∈ A ∧ (u < B n ∨
    ∃ a < B n, B n*j + a ∈ A ∧ u ≤ a + L n)}

def rich (W : Set ℕ) : Prop := ∃ x ∈ W, ∃ y ∈ W, x < y

def deck (A : Set ℕ) (n : ℕ) : Set (Set ℕ) :=
  {W | rich W ∧ ∃ j > 0, patch A n j = W}

def width (A : Set ℕ) (n : ℕ) := (deck A n).ncard

def covers (F : Set (Set ℕ)) (n M : ℕ) : Prop :=
  ∀ t : ℕ, t + M ≤ L n →
    ∃ W ∈ F, ∃ a ∈ W, ∃ b ∈ W, a + t < b ∧ b ≤ a + t + M

def often (A : Set ℕ) (r : ℕ) : Prop := ∀ N, ∃ n ≥ N, r ≤ width A n

def controlled (A : Set ℕ) (r : ℕ) : Prop :=
  ∃ M > 0, ∀ n : ℕ, ∀ F ⊆ deck A n, r ≤ F.ncard → covers F n M

def passes (A : Set ℕ) (k : ℕ) : Prop :=
  ∃ r : ℕ, 1 ≤ r ∧ r ≤ k ∧ often A r ∧ controlled A r

theorem offset {A : Set ℕ} {n j u : ℕ} (h : u ∈ patch A n j) : u < B n + L n := by
  obtain ⟨_,h | ⟨a,ha,_,he⟩⟩ := h <;> omega

theorem finite_deck (A : Set ℕ) (n : ℕ) : (deck A n).Finite := by
  refine (finite_Iio (B n + L n)).powerset.subset ?_
  rintro W ⟨_,j,_,rfl⟩ u hu
  exact offset hu

theorem mono {F G : Set (Set ℕ)} {n c M : ℕ} (h : covers F n c)
    (sub : F ⊆ G) (mc : c ≤ M) : covers G n M := by
  intro t ht
  obtain ⟨W,hw,a,ha,b,hb,hl,hr⟩ := h t (by omega)
  exact ⟨W,sub hw,a,ha,b,hb,hl,by omega⟩

/-- At every scale the complete set of patches is covered with the
original gap bound. The witness comes from a pair beyond the first block. -/
theorem full {A : Set ℕ} {M : ℕ} (h : ∀ z : ℤ,
    ∃ d ∈ D_A A, z ≤ d ∧ d < z + (M : ℤ)) (n : ℕ) : covers (deck A n) n M := by
  intro t ht
  obtain ⟨d,hd,hl,hr⟩ := h ((t:ℤ)+1)
  obtain ⟨b,a,hb,ha,_,hN,he⟩ := (mem_iff _ _).mp hd (B n)
  let j := a / B n
  let u := a % B n
  have hj : 0 < j := Nat.div_pos hN (pos n)
  have hu : u < B n := Nat.mod_lt a (pos n)
  have eq : B n*j + u = a := Nat.div_add_mod _ _
  let v := b - B n*j
  have ev : B n*j + v = b := by unfold v; omega
  have pu : u ∈ patch A n j := ⟨eq.symm ▸ ha, Or.inl hu⟩
  have pv : v ∈ patch A n j := by
    refine ⟨?_, Or.inr ⟨u,hu,?_,by omega⟩⟩
    · rwa [ev]
    · rwa [eq]
  exact ⟨_,⟨⟨u,pu,v,pv,by omega⟩,j,hj,rfl⟩,u,pu,v,pv,by omega,by omega⟩

/-- One-sided for arbitrary inputs. The same constant works. -/
theorem sound {A : Set ℕ} {r M : ℕ} (ho : often A r) (_hm : 0 < M)
    (hc : ∀ n : ℕ, ∀ F ⊆ deck A n, r ≤ F.ncard → covers F n M) :
    ∀ z : ℤ, ∃ d ∈ D_A A, z ≤ d ∧ d < z + (M : ℤ) := by
  have hpos : ∀ t : ℕ, ∃ d ∈ D_A A, (t:ℤ) < d ∧ d ≤ (t:ℤ) + M := by
    intro t
    let V := {d : ℤ | (t:ℤ) < d ∧ d ≤ (t:ℤ) + M}
    by_contra hb
    have hv : V.Finite := (finite_Ioc _ _)
    have hlim : ∀ d ∈ V, ∃ N : ℕ, ∀ a b : ℕ, a ∈ A → b ∈ A → N ≤ a → N ≤ b →
        (a:ℤ) - b ≠ d := by
      intro d hd
      have hno : d ∉ D_A A := fun hg => hb ⟨d,hg,hd⟩
      rw [mem_iff] at hno
      exact not_forall.mp hno |>.imp fun _ h _ _ ha hb ha' hb' he =>
        h ⟨_,_,ha,hb,ha',hb',he⟩
    choose! cut hcut using hlim
    obtain ⟨N,hN⟩ := (hv.image cut).exists_le
    obtain ⟨n,hn,hw⟩ := ho (t+M+N)
    have hg := grow n
    obtain ⟨W,⟨_,j,hj,rfl⟩,a,ha,b,hb',hl,hr⟩ :=
      hc n _ (Set.Subset.refl _) hw t (by omega)
    have hs : N ≤ B n*j := by
      have := Nat.le_mul_of_pos_right (B n) hj
      have := size n
      omega
    let d := ((B n*j+b:ℕ):ℤ) - (B n*j+a:ℕ)
    have hd : d ∈ V := by change (t:ℤ) < d ∧ d ≤ (t:ℤ)+M; unfold d; omega
    have hh := hN _ (mem_image_of_mem cut hd)
    exact hcut d hd _ _ hb'.1 ha.1 (by omega) (by omega) rfl
  intro z
  by_cases hz : 0 < z
  · obtain ⟨d,hd,hl,hr⟩ := hpos (z-1).toNat
    exact ⟨d,hd,by omega,by omega⟩
  by_cases hh : 0 < z + M
  · obtain ⟨_,hd,_⟩ := hpos 0
    exact ⟨0,zero_mem hd,by omega,hh⟩
  obtain ⟨d,hd,hl,hr⟩ := hpos (-z-M).toNat
  have hneg : -d ∈ D_A A := by
    apply (mem_iff _ _).mpr
    intro N
    obtain ⟨a,b,ha,hb,ha',hb',he⟩ := (mem_iff _ _).mp hd N
    exact ⟨b,a,hb,ha,hb',ha',by omega⟩
  exact ⟨-d,hneg,by omega,by omega⟩

theorem sufficient {A : Set ℕ} {k : ℕ} (p : passes A k) : HasBoundedGaps (D_A A) := by
  obtain ⟨_,_,_,ho,M,hm,hc⟩ := p
  exact ⟨M,hm,sound ho hm hc⟩

/-- Eventual upper bound on the number of different rich patches. -/
def limited (A : Set ℕ) (k : ℕ) : Prop := ∃ N, ∀ n ≥ N, width A n ≤ k

theorem maximal {A : Set ℕ} {k : ℕ} (h : limited A k) :
    ∃ r ≤ k, often A r ∧ limited A r := by
  let r := Nat.findGreatest (often A) k
  have hr : r ≤ k := Nat.findGreatest_le k
  have ho : often A r := Nat.findGreatest_spec (Nat.zero_le k)
    (show often A 0 from fun N => ⟨N,le_rfl,Nat.zero_le _⟩)
  refine ⟨r,hr,ho,?_⟩
  by_cases he : r = k
  · rwa [he]
  have no : ¬ often A (r+1) :=
    Nat.findGreatest_is_greatest (Nat.lt_succ_self r) (by omega)
  unfold often at no
  push Not at no
  obtain ⟨N,hN⟩ := no
  exact ⟨N,fun n hn => Nat.le_of_lt_succ (hN n hn)⟩

/-- An exact criterion under an eventual cap. Smaller values of k
give one-sided certificates without any hypothesis on the other levels. -/
theorem classified {A : Set ℕ} {k : ℕ} (hw : limited A k) :
    HasBoundedGaps (D_A A) ↔ passes A k := by
  refine ⟨?_,sufficient⟩
  rintro ⟨M,hm,h⟩
  obtain ⟨r,hr,ho,N,hN⟩ := maximal hw
  have hp : 1 ≤ r := by
    let n := N + M
    have hg := grow n
    obtain ⟨W,hW,_⟩ := full h n 0 (by unfold n at *; omega)
    have hpos : 0 < width A n := (Set.ncard_pos (finite_deck A n)).mpr ⟨W,hW⟩
    exact hpos.trans_le (hN n (Nat.le_add_right _ _))
  refine ⟨r,hp,hr,ho,M + L N,by omega,?_⟩
  intro n F hs hc
  by_cases hn : N ≤ n
  · have eq : F = deck A n :=
      Set.eq_of_subset_of_ncard_le hs ((hN n hn).trans hc) (finite_deck A n)
    rw [eq]
    exact mono (full h n) (Set.Subset.refl _) (by omega)
  intro t ht
  have hlt : L n ≤ L N := Nat.pow_le_pow_right (by decide : 0 < 3) (le_of_not_ge hn)
  omega

end
end Erdos332.Patch

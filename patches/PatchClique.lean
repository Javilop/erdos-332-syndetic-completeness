import PatchSample

/-! A graph on a ternary digit set. A nonsyndetic symmetric relation
has arbitrarily large independent sets, obtained by doubling. -/
namespace Erdos332.Patch
open Set
open scoped Classical
noncomputable section
set_option autoImplicit false

def reflected (S : Set ℤ) := ∀ z ∈ S, -z ∈ S

def free (S : Set ℤ) (F : Set ℕ) :=
  ∀ x ∈ F, ∀ y ∈ F, x ≠ y → (x:ℤ) - y ∉ S

def boundedFree (S : Set ℤ) (q H : ℕ) :=
  ∀ m, ∀ F ⊆ fan q m, H ≤ F.ncard → ¬free S F

theorem flip (A : Set ℕ) : reflected (D_A A) := by
  intro d hd
  apply (mem_iff _ _).mpr
  intro N
  obtain ⟨a,b,ha,hb,ha',hb',he⟩ := (mem_iff _ _).mp hd N
  exact ⟨b,a,hb,ha,hb',ha',by omega⟩

theorem avoid_multiple {S : Set ℤ} (h : ¬ HasBoundedGaps S) (m : ℕ) :
    ∃ z : ℤ, (3:ℤ)^m ∣ z ∧ z ≠ 0 ∧
      ∀ a b : ℕ, 2*a < 3^m → 2*b < 3^m → z + a - b ∉ S := by
  have ht : 0 < (3:ℕ)^m := Nat.pow_pos (by decide)
  have he : ¬∀ z : ℤ, ∃ d ∈ S, z ≤ d ∧ d < z+((5 * 3^m : ℕ):ℤ) :=
    fun h' => h ⟨5*3^m,by omega,h'⟩
  obtain ⟨u,hu⟩ := not_forall.mp he
  let Q := (3:ℤ)^m
  have hp : 0 < Q := by unfold Q; exact_mod_cast ht
  let w := u+2*Q
  let v := w - w%Q
  have h1 := Int.emod_nonneg w hp.ne'
  have h2 := Int.emod_lt_of_pos w hp
  have h3 := Int.emod_add_mul_ediv w Q
  have hv : Q ∣ v := ⟨w/Q,by unfold v; omega⟩
  have hq : (3^m:ℕ) = Q := by simp [Q]
  have hw : u+Q < v ∧ v ≤ u+2*Q := by unfold v w at *; omega
  push_cast at hu
  by_cases hh : v = 0
  · refine ⟨Q,dvd_refl _,hp.ne',?_⟩
    intro a b ha hb hd
    exact hu ⟨_,hd,by unfold Q at *; omega,by unfold Q at *; omega⟩
  refine ⟨v,hv,hh,?_⟩
  intro a b ha hb hd
  exact hu ⟨_,hd,by unfold Q at *; omega,by unfold Q at *; omega⟩

theorem double_free {S : Set ℤ} (hs : reflected S) (h : ¬ HasBoundedGaps S)
    {q m : ℕ} (hm : q ≤ m) {F : Set ℕ} (hf : F ⊆ fan q m) (hr : free S F) :
    ∃ n ≥ q, ∃ W ⊆ fan q n, free S W ∧ W.ncard = 2*F.ncard := by
  obtain ⟨z,hz,hne,hno⟩ := avoid_multiple h m
  let n := m + 2*z.natAbs
  have hmn : m ≤ n := by unfold n; omega
  have hg : (n:ℤ) < (3:ℤ)^n := by exact_mod_cast (Nat.lt_pow_self (n := n) (by decide : 1 < 3))
  obtain ⟨a,ha,b,hb,hab⟩ := realize hmn z hz (by unfold n at *; omega) (by unfold n at *; omega)
  have sub : ∀ c ∈ fan m n, shift c F ⊆ fan q n := by
    rintro c hc _ ⟨x,hx,rfl⟩
    exact (splitFan hmn _).mpr ⟨c,by rwa [max_eq_right hm],x,hf hx,rfl⟩
  have cross : ∀ x ∈ shift a F, ∀ y ∈ shift b F, (x:ℤ) - y ∉ S := by
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
    have := hno x y (shortFan (hf hx)) (shortFan (hf hy))
    rwa [show (((a+x:ℕ):ℤ) - (b+y:ℕ)) = z+x-y by omega]
  have dis : Disjoint (shift a F) (shift b F) := by
    apply disjoint_left.mpr
    rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,he⟩
    have hx' := shortFan (hf hx)
    have hy' := shortFan (hf hy)
    change b + y = a + x at he
    have hl : (3:ℕ)^m ≤ z.natAbs := by
      simpa [Int.natAbs_pow] using (Nat.le_of_dvd (Int.natAbs_pos.mpr hne) (Int.natAbs_dvd_natAbs.mpr hz))
    omega
  have sameShift : ∀ c, free S (shift c F) := by
    rintro c _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ hn
    rw [show (((c+x:ℕ):ℤ) - (c+y:ℕ)) = (x:ℤ)-y by omega]
    change c + x ≠ c + y at hn
    exact hr _ hx _ hy (by omega)
  have fin := (fan_finite _ _).subset hf
  refine ⟨n,hm.trans hmn,_,union_subset (sub _ ha) (sub _ hb),?_,?_⟩
  · rintro x (hx|hx) y (hy|hy) hn
    · exact sameShift a _ hx _ hy hn
    · exact cross _ hx _ hy
    · intro hd
      exact cross _ hy _ hx (by rw [show (y:ℤ)-x = -((x:ℤ)-y) by omega]; exact hs _ hd)
    · exact sameShift b _ hx _ hy hn
  · rw [ncard_union_eq dis (fin.image _) (fin.image _),shift_size,shift_size,two_mul]

theorem force {S : Set ℤ} {q H : ℕ} (hs : reflected S)
    (h : boundedFree S q H) : HasBoundedGaps S := by
  by_contra hb
  have large (j : ℕ) : ∃ n ≥ q, ∃ F ⊆ fan q n, free S F ∧ j < F.ncard := by
    induction j with
    | zero =>
      refine ⟨q,le_rfl,{0},singleton_subset_iff.mpr (startFan _ _),?_,by simp⟩
      simp [free]
    | succ j ih =>
      obtain ⟨n,hn,F,hf,hr,hc⟩ := ih
      obtain ⟨d,hd,W,hw,hl,he⟩ := double_free hs hb hn hf hr
      exact ⟨d,hd,W,hw,hl,by omega⟩
  obtain ⟨d,_,F,hf,hr,hc⟩ := large H
  exact h _ _ hf hc.le hr

theorem sample_bound {A : Set ℕ} {q H J : ℕ} (h : lateSamples A q H J) (hj : 2 ≤ J) :
    boundedFree (D_A A) q H := by
  intro n F hf he hr
  obtain ⟨a,ha,b,hb,hn,hz⟩ := sample_pair h hj hf he
  exact hr _ ha _ hb hn hz

end
end Erdos332.Patch

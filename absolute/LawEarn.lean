import LawForm

/-! Lower bound. The recurrence predicate enters the proof that a
passing finite panel exists. It is not used by the observer. -/
namespace Erdos332.Quota.Law
open scoped Classical
set_option autoImplicit false

noncomputable def gain (A : Set ℕ) (d : ℕ) : ℕ := if (d : ℤ) ∈ D_A A then 1 else 0
noncomputable def bonus (A : Set ℕ) (z : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => gain A z + bonus A (z+1) k

variable {A : Set ℕ} {a : Tape} {z k m : ℕ}

theorem split_gain (A : Set ℕ) (z a b : ℕ) :
    bonus A z (a+b) = bonus A z a + bonus A (z+a) b := by
  induction a generalizing z with
  | zero => simp [bonus]
  | succ a ih =>
    rw [Nat.succ_add,bonus,bonus,ih,← Nat.add_assoc,show z+1+a = z+(a+1) by omega]

theorem earn_one (h : exactWidth A m) (hm : 0 < m) (hz : 0 < z) :
    1 ≤ bonus A z m := by
  obtain ⟨d,hd,hz',hu⟩ := (unsigned hm).mp h z hz
  let a := d-z
  let b := m-a-1
  have he : z+a = d := by unfold a;omega
  have hf : m = a+(b+1) := by unfold b;omega
  have hg : gain A d = 1 := ite_eq_left hd
  rw [hf,split_gain,he,bonus,hg]
  omega

theorem earn_all (h : exactWidth A m) (hm : 0 < m) (hz : 0 < z) (k : ℕ) :
    k+1 ≤ m*(bonus A z k+1) := by
  induction k using Nat.strong_induction_on generalizing z with
  | ind k ih =>
    by_cases hkm : k < m
    · rw [Nat.mul_add,Nat.mul_one]
      omega
    have hh := ih (k-m) (by omega) (by omega : 0 < z+m)
    have hx : bonus A z k = bonus A z m + bonus A (z+m) (k-m) := by
      simpa only [Nat.add_sub_of_le (le_of_not_gt hkm)] using split_gain A z m (k-m)
    have hg := Nat.mul_le_mul_left m (earn_one h hm hz)
    rw [hx,add_assoc,Nat.mul_add]
    rw [Nat.mul_one] at hg
    omega

theorem site_in (hi : A.Infinite) (u : ℕ) : ∃ x ∈ A, u ≤ x := by
  by_contra! h
  exact hi ((Set.finite_Iic u).subset fun x hx => (h x hx).le)

theorem full_free (ha : reads a A) (hi : A.Infinite) (u : ℕ) :
    ∃ c, count a (sites 0 u c) = 2 := by
  obtain ⟨x,hx,hux⟩ := site_in hi u
  obtain ⟨y,hy,hxy⟩ := site_in hi (x+1)
  obtain ⟨c,hc⟩ := realize_pair hux hxy (Or.inl (rfl : (0:ℕ) = 0))
  exact ⟨c,by rw [hc]; simp [count,bit,(ha x).mpr hx,(ha y).mpr hy]⟩

theorem site_pay (ha : reads a A) (hi : A.Infinite) (hz : 0 < z) (u : ℕ) :
    ∃ c, 1 + gain A z ≤ count a (sites z u c) := by
  by_cases hd : (z : ℤ) ∈ D_A A
  · obtain ⟨y,x,hy,hx,_,hux,hxy⟩ := (mem_iff _ _).mp hd u
    obtain ⟨c,hc⟩ := realize_pair hux (by omega : x < y) (Or.inr (by omega : y = x+z))
    exact ⟨c,by rw [hc];simp [count,bit,(ha x).mpr hx,(ha y).mpr hy,gain,hd]⟩
  obtain ⟨x,hx,hux⟩ := site_in hi u
  obtain ⟨c,hc⟩ := realize_pair hux (by omega : x < x+z) (Or.inr rfl)
  exact ⟨c,by rw [hc];simp [count,bit,(ha x).mpr hx,gain,hd]⟩

theorem strip_earn (ha : reads a A) (hi : A.Infinite) (hz : 0 < z) (k u : ℕ) :
    ∃ c, k + bonus A z k ≤ count a (strip z k u c) := by
  induction k generalizing z u with
  | zero => exact ⟨0,by simp [strip,count,bonus]⟩
  | succ k ih =>
    obtain ⟨c,hc⟩ := site_pay ha hi hz u
    obtain ⟨d,hd⟩ := ih (by omega : 0 < z+1) (after u (sites z u c))
    refine ⟨Nat.pair c d,?_⟩
    rw [strip,(digits ..).1,(digits ..).2,count_add,bonus]
    omega

theorem block_earn (ha : reads a A) (hi : A.Infinite) (hz : 0 < z)
    (k u : ℕ) :
    ∃ c, k + 2 + bonus A z k ≤ count a (block z k u c) := by
  obtain ⟨c,hc⟩ := full_free ha hi u
  obtain ⟨d,hd⟩ := strip_earn ha hi hz k (after u (sites 0 u c))
  refine ⟨Nat.pair c d,?_⟩
  unfold block
  rw [(digits ..).1,(digits ..).2,count_add,hc]
  omega

end Erdos332.Quota.Law

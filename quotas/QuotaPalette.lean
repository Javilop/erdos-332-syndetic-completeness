import QuotaRange

/-! A single explicit colouring. Run lengths are unbounded across colours,
but bounded within each colour. -/
namespace Erdos332.Quota
open scoped Classical
set_option autoImplicit false

def fence : ℕ → ℕ
  | 0 => 0
  | t+1 => fence t + label t + 1

theorem label_pos (t : ℕ) : 0 < label t := Nat.succ_pos _

theorem fence_strict : StrictMono fence := by
  apply strictMono_nat_of_lt_succ
  intro t
  rw [fence]
  omega

noncomputable def indexOf (d : ℕ) := Nat.findGreatest (fun t => fence t ≤ d) d

theorem segment (d : ℕ) : fence (indexOf d) ≤ d ∧ d < fence (indexOf d + 1) := by
  constructor
  · exact Nat.findGreatest_spec (P := fun i => fence i ≤ d) (Nat.zero_le d)
      (by change 0 ≤ d; omega)
  by_contra hn
  have h : fence (indexOf d + 1) ≤ d := by omega
  have hu : indexOf d + 1 ≤ fence (indexOf d + 1) := fence_strict.id_le _
  have hx : indexOf d + 1 ≤ indexOf d :=
    Nat.le_findGreatest (P := fun i => fence i ≤ d) (le_trans hu h) h
  omega

noncomputable def ink (d : ℕ) : ℕ :=
  if d = fence (indexOf d) then 0 else label (indexOf d)

theorem index_interval {d t : ℕ} (h : fence t ≤ d) (h' : d < fence (t+1)) :
    indexOf d = t := by
  obtain ⟨hl,hu⟩ := segment d
  have := fence_strict.lt_iff_lt.mp (lt_of_le_of_lt hl h')
  have := fence_strict.lt_iff_lt.mp (lt_of_le_of_lt h hu)
  omega

theorem at_fence (t : ℕ) : ink (fence t) = 0 := by
  unfold ink
  rw [index_interval (le_refl (fence t)) (fence_strict (Nat.lt_succ_self t))]
  simp

theorem inside_run {d t : ℕ} (hl : fence t < d) (hu : d < fence (t+1)) :
    ink d = label t := by
  unfold ink
  rw [index_interval hl.le hu,ite_eq_right (ne_of_gt hl)]

theorem changes (d : ℕ) : ∃ y : ℕ, d < y ∧ y ≤ d + ink d + 1 ∧ ink y ≠ ink d := by
  obtain ⟨hl,hu⟩ := segment d
  by_cases h : d = fence (indexOf d)
  · have hm := label_pos (indexOf d)
    have h1 : d+1 < fence (indexOf d+1) := by rw [fence]; omega
    have h2 := inside_run (t := indexOf d) (show fence (indexOf d) < d+1 by omega) h1
    have h3 := at_fence (indexOf d)
    rw [← h] at h3
    exact ⟨d+1,by omega,by omega,by omega⟩
  have h1 := inside_run (show fence (indexOf d) < d by omega) hu
  have h2 := at_fence (indexOf d+1)
  have h3 := label_pos (indexOf d)
  refine ⟨fence (indexOf d+1),hu,?_,by omega⟩
  rw [fence]
  omega

theorem color_thin (i : ℕ) : ¬thick {d | ink d = i} := by
  intro ht
  obtain ⟨d,_,hd⟩ := ht (i+2) (by omega)
  have he : ink d = i := hd d le_rfl (by omega)
  obtain ⟨y,hl,hr,hn⟩ := changes d
  exact hn ((show ink y = i from hd y hl.le (by omega)).trans he.symm)

theorem full_run {m : ℕ} (hm : 0 < m) (K : ℕ) :
    ∃ z, K < z ∧ ∀ d : ℕ, z ≤ d → d < z+m → ink d = m := by
  let t := Nat.pair (m-1) K
  have ht : K ≤ t := Nat.right_le_pair _ _
  have hf : t ≤ fence t := fence_strict.id_le t
  have hl : label t = m := by
    unfold label t
    rw [Nat.unpair_pair]
    dsimp
    omega
  refine ⟨fence t+1,by omega,fun d hd he => ?_⟩
  exact (inside_run (t := t) (by omega) (by rw [fence]; omega)).trans hl

def palette (x y : ℕ) : Prop := 0 < x ∧ 0 < y ∧ ink x ≠ ink y

theorem palette_available : available palette := by
  intro x hx
  obtain ⟨y,hy,_,hne⟩ := changes x
  exact ⟨y,hx,by omega,Ne.symm hne⟩

theorem palette_controls : controls palette := by
  intro T hp ht hi
  obtain ⟨x,_,hx⟩ := ht 1 (by decide)
  have h := hx x le_rfl (by omega)
  apply color_thin (ink x)
  intro m hm
  obtain ⟨z,hz,hf⟩ := ht m hm
  refine ⟨z,hz,fun y hy hy' => ?_⟩
  have hh := hf y hy hy'
  show ink y = ink x
  by_contra hn
  exact hi y x ⟨hp y hh,hp x h,hn⟩ hh h

end Erdos332.Quota

import FixDiagonal

/-! A continuous divisibility test. Every sufficient property accepting
all supersets of positive-modulus lattices already receives a reduction
of eventual zero. -/
namespace Erdos332.Quota.Law.Fixed
set_option autoImplicit false

theorem monotone_lower {A B : Set ℕ} (h : A ⊆ B) {m : ℕ} (hh : lower (tape A) m) :
    lower (tape B) m := by
  obtain ⟨K,hK⟩ := hh
  refine ⟨K,fun t ht => ?_⟩
  obtain ⟨c,hc,hw⟩ := hK t ht
  exact ⟨c,hc,fun s hs => le_trans (hw s hs) (Nat.mul_le_mul_left _ (subcount h _))⟩

def grid (d : ℕ) := {n : ℕ | d ∣ n}

theorem re_grid (d : ℕ) : REPred (fun n => n ∈ grid d) := by
  have hc : ComputablePred (fun n : ℕ => n % d = 0) :=
    (Primrec.eq.comp (Primrec.nat_mod.comp Primrec.id (Primrec.const d))
      (Primrec.const 0)).computablePred
  exact hc.to_re.of_eq fun _ => Nat.dvd_iff_mod_eq_zero.symm

theorem grid_width {d : ℕ} (hd : 0 < d) : exactWidth (grid d) d := by
  apply (unsigned hd).mpr
  intro z hz
  let v := d * ((z-1)/d + 1)
  have he : z ≤ v ∧ v < z+d := by
    have := Nat.div_add_mod (z-1) d
    have := Nat.mod_lt (z-1) hd
    unfold v
    rw [Nat.mul_add,Nat.mul_one]
    omega
  refine ⟨v,(mem_iff ..).mpr ?_,he⟩
  intro N
  have hh := Nat.le_mul_of_pos_left N hd
  exact ⟨d*N+v,d*N,Nat.dvd_add (Nat.dvd_mul_right _ _) (Nat.dvd_mul_right _ _),
    Nat.dvd_mul_right _ _,by omega,hh,by omega⟩

def divisibility (b : Tape) := {n : ℕ | ∀ j ≤ n, b j = true → j+1 ∣ n}
def eventuallyZero (b : Tape) := ∃ k, ∀ j ≥ k, b j = false

theorem divisible_limit {b : Tape} (h : eventuallyZero b) :
    erdos_332.answer (divisibility b) := by
  obtain ⟨k,hk⟩ := h
  have hp := Nat.factorial_pos k
  have hs : grid k.factorial ⊆ divisibility b := by
    intro n hn j _ hj
    have hlt : j < k := lt_of_not_ge (fun hh => by simp [hk j hh] at hj)
    exact Nat.dvd_trans (Nat.dvd_factorial (Nat.succ_pos j) hlt) hn
  exact ⟨_,hp,monotone_lower hs (lower_re (re_grid _) (exact_target (grid_width hp)))⟩

theorem divisible_only {b : Tape} (h : HasBoundedGaps (D_A (divisibility b))) :
    eventuallyZero b := by
  obtain ⟨m,hm,hw⟩ := h
  obtain ⟨d,hd,hp,_⟩ := (unsigned hm).mp hw 1 (by decide)
  refine ⟨d,fun j hj => Bool.eq_false_iff.mpr fun he => ?_⟩
  obtain ⟨x,y,hx,hy,hx',hy',hg⟩ := (mem_iff ..).mp hd j
  have hh := Nat.dvd_sub (hx j hx' he) (hy j hy' he)
  have := Nat.le_of_dvd (by omega : 0 < x-y) hh
  omega

theorem divisible_continuous : Continuous (fun b => tape (divisibility b)) := by
  apply continuous_pi
  intro i
  constructor
  intro s _
  apply open_local (P := fun b => tape (divisibility b) i ∈ s) (i+1)
  intro b c h
  have hh : tape (divisibility b) i = tape (divisibility c) i := by
    apply Bool.eq_iff_iff.mpr
    rw [tape_reads,tape_reads]
    exact ⟨fun hb j hj hc => hb j hj ((h j (Nat.lt_succ_of_le hj)).trans hc),
           fun hc j hj hb => hc j hj ((h j (Nat.lt_succ_of_le hj)).symm.trans hb)⟩
  rw [hh]
  exact fun hs => hs

theorem fin_reduction : Continuous (fun b => tape (divisibility b)) ∧
    ∀ b, erdos_332.answer (divisibility b) ↔ eventuallyZero b :=
  ⟨divisible_continuous,fun _ => ⟨fun h => divisible_only (erdos_332 _ h),divisible_limit⟩⟩

end Erdos332.Quota.Law.Fixed

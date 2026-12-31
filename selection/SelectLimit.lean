import SelectFusion

/-! The two inputs of the obstruction. The larger one has every signed
difference recurring. The smaller one has only zero. -/
namespace Erdos332.Quota.Select
set_option autoImplicit false

variable {E : Menu} (h : localOnGood E)

def pale : Set ℕ := {x | ∃ s, x < (frame h s).lock ∧ x ∈ (frame h s).core}
noncomputable def full : Set ℕ := pale h ∪ Set.range (red h)

theorem lock_growth (s : ℕ) : s ≤ (frame h s).lock := (locks h).id_le s

theorem pale_agrees (s : ℕ) : agrees (frame h s).core (pale h) (frame h s).lock := by
  intro x hx
  refine ⟨fun h1 => ⟨s,hx,h1⟩,?_⟩
  rintro ⟨t,ht,hy⟩
  rcases le_total t s with h1|h1
  · exact (prefix_agreement h h1 x ht).mp hy
  exact (prefix_agreement h h1 x hx).mpr hy

theorem pale_cut (s : ℕ) : agrees (frame h s).core (pale h) (cut h (frame h s) s) := by
  intro x hx
  obtain ⟨_,u,v,t,_⟩ := ladder h (frame h s) s
  refine (agrees_step h (frame h s) s x hx).trans (pale_agrees h (s+1) x ?_)
  rw [frame]
  omega

theorem at_mark (s : ℕ) :
    (frame h s).lock + s < cut h (frame h s) s ∧
    cut h (frame h s) s < leftAt h s ∧
    leftAt h s < red h s ∧ red h s + 1 = (frame h (s+1)).lock := by
  obtain ⟨a,b,c,d,_⟩ := ladder h (frame h s) s
  exact ⟨a,show cut h (frame h s) s < addLeft h (frame h s) s by omega,c,d⟩

theorem red_mono : StrictMono (red h) := by
  apply strictMono_nat_of_lt_succ
  intro s
  obtain ⟨_,_,_,a⟩ := at_mark h s
  obtain ⟨b,c,d,_⟩ := at_mark h (s+1)
  omega

theorem left_kept (s : ℕ) : leftAt h s ∈ pale h := by
  obtain ⟨_,_,a,b⟩ := at_mark h s
  exact ⟨s+1,by omega,Or.inr (Or.inl rfl)⟩

theorem full_agrees (s : ℕ) : agrees (frame h s).input (full h) (cut h (frame h s) s) := by
  intro x hx
  change x ∈ (frame h s).core ∪ (frame h s).extra ↔ x ∈ pale h ∪ Set.range (red h)
  rw [Set.mem_union,Set.mem_union,pale_cut h s x hx,marks_before]
  refine or_congr Iff.rfl ⟨?_,?_⟩
  · rintro ⟨j,_,rfl⟩
    exact ⟨j,rfl⟩
  rintro ⟨j,rfl⟩
  have ha := (at_mark h s).2
  exact ⟨j,(red_mono h).lt_iff_lt.mp (by omega),rfl⟩

theorem left_high (s : ℕ) : s ≤ leftAt h s := by
  obtain ⟨a,b,_⟩ := at_mark h s
  omega

theorem pale_d : D_A (pale h) = {0} := by
  have small (d : ℕ) (hd : 0 < d) (hm : (d : ℤ) ∈ D_A (pale h)) : False := by
    obtain ⟨x,y,hx,hy,_,huy,hxy⟩ := (mem_iff _ _).mp hm (frame h d).lock
    let t := d+x+y+1
    have hg := lock_growth h t
    have tx : x < t := by unfold t;omega
    have ty : y < t := by unfold t;omega
    have ex := (pale_agrees h t x (tx.trans_le hg)).mpr hx
    have ey := (pale_agrees h t y (ty.trans_le hg)).mpr hy
    have hh := spacing h (show d ≤ t by unfold t;omega) y ey x ex huy (by omega)
    omega
  ext d
  constructor
  · intro hm
    change d = 0
    rcases lt_trichotomy d 0 with lt|eq|gt
    · exact (small (-d).toNat (by omega) (by
        rw [show ((-d).toNat : ℤ) = -d by omega]
        exact symmetry _ hm)).elim
    · exact eq
    exact (small d.toNat (by omega) (by rwa [show (d.toNat : ℤ) = d by omega])).elim
  rintro (rfl : d = 0)
  apply (mem_iff _ _).mpr
  exact fun N => ⟨_,_,left_kept h N,left_kept h N,left_high h N,left_high h N,by omega⟩

theorem full_d : D_A (full h) = Set.univ := by
  have allpos (d : ℕ) (hd : 0 < d) : (d : ℤ) ∈ D_A (full h) := by
    apply (mem_iff _ _).mpr
    intro N
    let s := Nat.pair (d-1) N
    have hn : N ≤ s := Nat.right_le_pair _ _
    have hl : label s = d := by
      unfold label s
      rw [Nat.unpair_pair]
      dsimp
      omega
    have he : red h s = leftAt h s + d := by rw [← hl]; rfl
    have ht := hn.trans (left_high h s)
    exact ⟨red h s,leftAt h s, Or.inr ⟨s,rfl⟩,Or.inl (left_kept h s),by omega,ht,by omega⟩
  apply Set.eq_univ_of_forall
  intro d
  rcases lt_trichotomy d 0 with lt|eq|gt
  · have hh := symmetry _ (allpos (-d).toNat (by omega))
    rwa [show -((-d).toNat : ℤ) = d by omega] at hh
  · rw [eq]
    exact width_zero (allpos 1 (by decide))
  have hh := allpos d.toNat (by omega)
  rwa [show (d.toNat : ℤ) = d by omega] at hh

theorem full_good : Good (full h) := by
  rw [Good,full_d]
  exact ⟨1,by decide,fun z => ⟨z,Set.mem_univ _,le_rfl,by omega⟩⟩

theorem pale_bad : ¬Good (pale h) := by
  rw [Good,pale_d]
  rintro ⟨_,_,hw⟩
  obtain ⟨d,(rfl : d = 0),hu,_⟩ := hw 1
  omega

theorem red_spacing (i s t : ℕ) (hi : i ≤ t) (hst : s < t) :
    red h s + t + E i (full h) (span t) < red h t := by
  have hh := cut_frozen h (frame h t) t _ (full_good h) (full_agrees h t) hi
  have hu : (frame h (s+1)).lock ≤ (frame h t).lock := (locks h).monotone hst
  obtain ⟨_,_,_,hs⟩ := at_mark h s
  obtain ⟨_,hx,hy,_⟩ := at_mark h t
  omega

end Erdos332.Quota.Select

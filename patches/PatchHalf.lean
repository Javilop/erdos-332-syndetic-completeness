import PatchMajority

namespace Erdos332.Patch
open Set
open scoped Classical
noncomputable section
set_option autoImplicit false

/-- Pin ternary digit r to one. -/
def pinned (r : ℕ) : Set ℕ := {x | x ∈ ternary ∧
  ∃ b u : ℕ, 3^(r+1) ∣ b ∧ 2*u < 3^r ∧ x = b+(3^r+u)}

theorem pin_shift {x : ℕ} (h : x ∈ ternary) (r : ℕ) :
    x ∈ pinned r ∨ 3^r+x ∈ pinned r := by
  obtain ⟨d,hd⟩ := h
  have hh := fan_expand hd (Nat.le_add_right d (r+1))
  have hl := Nat.le_add_left (r+1) d
  obtain ⟨b,hb,u,hu,rfl⟩ := (splitFan hl _).mp hh
  have hv : 3^(r+1) ∣ b := by simpa using divFan hb
  obtain ⟨v,hv',he|⟨_,rfl⟩⟩ := hu
  · subst u
    have hm : 3^r+v ∈ fan 0 (r+1) := ⟨v,hv',Or.inr ⟨Nat.zero_le _,rfl⟩⟩
    have hc : b+(3^r+v) ∈ fan 0 (d+(r+1)) :=
      (splitFan hl _).mpr ⟨b,hb,_,hm,rfl⟩
    right
    rw [show 3^r+(b+v) = b+(3^r+v) by omega]
    exact ⟨⟨_,hc⟩,b,v,hv,shortFan hv',rfl⟩
  exact Or.inl ⟨⟨d,hd⟩,b,v,hv,shortFan hv',rfl⟩

theorem pin_half (r : ℕ) (f : ℕ → Prop) (p : ℕ → ℕ) {H J : ℕ}
    (hj : J ≤ (H+1)/2) : samples (pinned r) f p H J := by
  intro d _ F hf he
  let V := hits (pinned r) F 0
  let W := hits (pinned r) F (3^r)
  have hu : F ⊆ V ∪ W := by
    intro x hx
    rcases pin_shift ⟨d,extendFan (hf hx) le_rfl⟩ r with ha | ha
    · exact Or.inl ⟨hx,by simpa using ha⟩
    exact Or.inr ⟨hx,ha⟩
  have hfin := (fan_finite _ _).subset hf
  have hv : V.Finite := hfin.subset fun _ hx => hx.1
  have hw : W.Finite := hfin.subset fun _ hx => hx.1
  have hc := (ncard_le_ncard hu (hv.union hw)).trans (ncard_union_le V W)
  by_cases hh : J ≤ V.ncard
  · exact ⟨0,hh⟩
  exact ⟨3^r,show J ≤ W.ncard by omega⟩

theorem pin_misses (r : ℕ) : ¬ gap (pinned r) (3^r) := by
  intro h
  obtain ⟨z,hz,hl,hr⟩ := h (3^r)
  obtain ⟨a,b,⟨_,x,u,hx,hu,rfl⟩,⟨_,y,v,hy,hv,rfl⟩,_,_,he⟩ :=
    (mem_iff _ _).mp hz 0
  have hq : ((3^r:ℕ):ℤ) = 3^r := by simp
  have hxy : y < x := by omega
  have hd := Nat.dvd_sub hx hy
  have := Nat.le_of_dvd (Nat.sub_pos_of_lt hxy) hd
  rw [pow_succ] at this
  omega

end
end Erdos332.Patch

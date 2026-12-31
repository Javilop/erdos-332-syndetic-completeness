import PatchSlab

namespace Erdos332.Patch
open Set
open scoped Classical
noncomputable section
set_option autoImplicit false

def returns (f : ℕ → Prop) (p : ℕ → ℕ) (q : ℕ) : Prop :=
  ∀ N, ∃ d ≥ N, f d ∧ p d = q

theorem reach {f : ℕ → Prop} {p : ℕ → ℕ} {q : ℕ} (h : returns f p q)
    {z : ℤ} (hz : (3:ℤ)^q ∣ z) : z ∈ D_A (stack f p) := by
  apply (mem_iff _ _).mpr
  intro N
  obtain ⟨d,hd,hf,hq⟩ := h (q+N+2*z.natAbs)
  have he : d < (3:ℕ)^d := Nat.lt_pow_self (by decide)
  have hu : (d:ℤ) < (3:ℤ)^d := by exact_mod_cast he
  obtain ⟨a,ha,b,hb,hab⟩ := realize (n := d) (by omega : q ≤ d) z hz (by omega) (by omega)
  rw [← hq] at ha hb
  refine ⟨3^d+a,3^d+b,⟨d,hf,a,ha,rfl⟩,⟨d,hf,b,hb,rfl⟩,by omega,by omega,?_⟩
  push_cast
  omega

theorem late {f : ℕ → Prop} {p : ℕ → ℕ} {z : ℤ} (hz : z ≠ 0)
    (h : z ∈ D_A (stack f p)) (N : ℕ) :
    ∃ d ≥ N, f d ∧ p d ≤ z.natAbs ∧ (3:ℤ)^(p d) ∣ z := by
  obtain ⟨x,y,⟨d,fd,hx⟩,⟨e,_,hy⟩,hx',hy',hxy⟩ :=
    (mem_iff _ _).mp h (3^(N+z.natAbs+1))
  have hd : N + z.natAbs ≤ d := by
    by_contra! hlt
    have hu := (extent hx).2
    have hv : (3:ℕ)^d ≤ 3^(N+z.natAbs) := Nat.pow_le_pow_right (by decide) hlt.le
    rw [pow_succ] at hx'
    omega
  have he : N + z.natAbs ≤ e := by
    by_contra! hlt
    have hu := (extent hy).2
    have hv : (3:ℕ)^e ≤ 3^(N+z.natAbs) := Nat.pow_le_pow_right (by decide) hlt.le
    rw [pow_succ] at hy'
    omega
  have eq : d = e := by
    rcases lt_trichotomy d e with hde|hi|hed
    · have hsep := separate hx hy hde
      have : d < (3:ℕ)^d := Nat.lt_pow_self (by decide)
      omega
    · exact hi
    · have hsep := separate hy hx hed
      have : e < (3:ℕ)^e := Nat.lt_pow_self (by decide)
      omega
  subst e
  have dv : (3:ℤ)^(p d) ∣ z := by
    obtain ⟨a,ha,rfl⟩ := hx
    obtain ⟨b,hb,rfl⟩ := hy
    have hs : (3:ℤ)^(p d) ∣ (a:ℤ) := by exact_mod_cast divFan ha
    have ht : (3:ℤ)^(p d) ∣ (b:ℤ) := by exact_mod_cast divFan hb
    have ee : z = (a:ℤ)-b := by omega
    rw [ee]
    exact Int.dvd_sub hs ht
  have ha := Int.natAbs_dvd_natAbs.mpr dv
  have hr : (3:ℕ)^(p d) ≤ z.natAbs := by
    simpa [Int.natAbs_pow] using (Nat.le_of_dvd (Int.natAbs_pos.mpr hz) ha)
  have : p d < (3:ℕ)^(p d) := Nat.lt_pow_self (by decide)
  exact ⟨d,by omega,fd,by omega,dv⟩

/-- The nonzero spectrum is exactly the union of subgroups from
recurring floors. These subgroups are nested. -/
theorem spectrum (f : ℕ → Prop) (p : ℕ → ℕ) {z : ℤ} (hz : z ≠ 0) :
    z ∈ D_A (stack f p) ↔ ∃ q, returns f p q ∧ (3:ℤ)^q ∣ z := by
  refine ⟨fun h => ?_,fun ⟨_,hr,hd⟩ => reach hr hd⟩
  by_contra! hn
  let S := {q : ℕ | q ≤ z.natAbs ∧ (3:ℤ)^q ∣ z}
  have hs : S.Finite := (finite_Iic z.natAbs).subset fun _ h => h.1
  have hm : ∀ q ∈ S, ∃ M, ∀ d ≥ M, f d → p d ≠ q := by
    intro q hq
    have hno : ¬returns f p q := fun hr => hn q hr hq.2
    unfold returns at hno
    push Not at hno
    exact hno
  choose! cut hcut using hm
  obtain ⟨M,hM⟩ := (hs.image cut).exists_le
  obtain ⟨d,hd,hf,hp,hdiv⟩ := late hz h M
  have hh : p d ∈ S := ⟨hp,hdiv⟩
  exact hcut _ hh d ((hM _ (mem_image_of_mem cut hh)).trans hd) hf rfl

theorem criterion (f : ℕ → Prop) (p : ℕ → ℕ) :
    HasBoundedGaps (D_A (stack f p)) ↔ ∃ q, returns f p q := by
  constructor
  · rintro ⟨M,_,h⟩
    obtain ⟨d,hd,hl,_⟩ := h 1
    obtain ⟨q,hq,_⟩ := (spectrum f p (by omega : d ≠ 0)).mp hd
    exact ⟨q,hq⟩
  · rintro ⟨q,hq⟩
    refine gaps_of_multiples (q := (3:ℕ)^q) (Nat.pow_pos (by decide)) ?_
    exact fun _ _ hdiv => reach hq (by simpa using hdiv)

end
end Erdos332.Patch

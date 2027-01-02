import OvThreshold
import OvOpen

/-! A fixed diagonal and at most six times the square of the height in marks.
Only unboundedly many heights are needed. -/
namespace Erdos332.Overlap
open Finset
noncomputable section
set_option autoImplicit false

def fixed (A : Set ℕ) (H : ℕ) : Prop :=
  ∃ (F : Finset ℕ) (r : ℝ) (m : ℕ) (u v : Row),
    sample A H F ∧ F.card ≤ 6*H^2 ∧ 0 < r ∧ rich m H u v ∧
    (∀ i j, i ≤ j → j < H →
      dot m (u i) (u j) - dot m (v i) (v j) =
        if i = j then r*H else r*(hits F (j-i) : ℝ)) ∧
    (∑ i ∈ range H, en m (u i)) ≤ H*2

def grid (A : Set ℕ) : Prop := ∀ n : ℕ, ∃ H, n < H ∧ fixed A H

theorem fixed_paid {A : Set ℕ} {H : ℕ} (hh : 0 < H) (h : fixed A H) :
    paid A 2 H := by
  obtain ⟨F,r,m,u,v,hs,_,hr,hg,hc,ht⟩ := h
  exact ⟨m,u,v,⟨hg,F,hs,r,r*H,hr,by positivity,hc⟩,ht⟩

theorem grid_valid {A : Set ℕ} (h : grid A) : HasBoundedGaps (D_A A) := by
  apply sound (b:=4)
  intro k hk
  obtain ⟨H,hH,hf⟩ := h (2*k)
  have he : 0 < H := by omega
  obtain ⟨m,u,v,fr,ht⟩ := fixed_paid he hf
  let l := H-k
  have lp : 0 < l := by unfold l;omega
  have hl : l+k = H := by unfold l;omega
  refine ⟨l*m,blend m l u,blend m l v,fr.blend lp hl.le,?_⟩
  intro i hi
  rw [en,blend_dot]
  apply (div_le_iff₀ (by positivity : 0 < (l:ℝ))).mpr
  have hv := shifted_sum (k:=l) (fun t => en m (u t)) (fun _ => en_nonneg _ _) hi
  rw [hl] at hv
  refine (hv.trans ht).trans ?_
  have h₀ : (H:ℝ) ≤ 2*(l:ℝ) := by exact_mod_cast (show H ≤ 2*l by unfold l;omega)
  linarith

theorem fixed_odd {A : Set ℕ} (h : ∀ d : ℕ, d%2=1 → (d:ℤ) ∈ D_A A)
    {H : ℕ} (hH : 0 < H) : fixed A H := by
  let f (d : ℕ) := if d%2=1 then 2*H else 0
  have hp : ∀ d, 0 < d → d < H → 0 < f d → (d:ℤ) ∈ D_A A := by
    intro d _ _ hd
    apply h
    unfold f at hd
    split at hd <;> omega
  obtain ⟨F,hs,sz,hf⟩ := bounded_profile f (3*H)
    (fun i _ => by unfold f;split <;> omega) hp
  have hn : (H:ℝ) ≠ 0 := by positivity
  refine ⟨F,(H:ℝ)⁻¹,H+1,zebra,stripe,hs,by convert sz using 1;ring,by positivity,?_,?_,?_⟩
  · intro s k hk he
    rw [zebra_energy he]
    linarith only [stripe_energy H s hk]
  · intro i j hij hj
    rw [zebra_dot H i j (by omega),stripe_dot]
    by_cases he : i=j
    · subst j
      simp [hn]
    · rw [ite_eq_right he,hf (j-i) (by omega) (by omega)]
      unfold f
      split_ifs <;> first | omega | norm_num;done | push_cast; field_simp;ring
  · have eq : ∀ i ∈ range H, en (H+1) (zebra i) = 2 := by
      intro i hi
      rw [en,zebra_dot H i i (mem_range.mp hi)]
      norm_num
    simp [sum_congr rfl eq]

theorem grid_odd {A : Set ℕ} (h : ∀ d : ℕ, d%2=1 → (d:ℤ) ∈ D_A A) : grid A :=
  fun n => ⟨n+1,by omega,fixed_odd h (by omega)⟩

theorem grid_islands {A : Set ℕ} (s j : ℕ → ℕ)
    (hs : ∀ n, n ≤ s n) (ha : ∀ n, s n ∈ A)
    (hb : ∀ n, s n + j n ∈ A)
    (hj : ∀ d : ℕ, 0 < d → ∀ N, ∃ n ≥ N, j n = d) : grid A := by
  apply grid_odd
  intro d hd
  rw [mem_iff]
  intro N
  obtain ⟨n,hn,he⟩ := hj d (by omega) N
  have h := hs n
  exact ⟨_,_,hb n,ha n,by omega,by omega,by omega⟩

theorem grid_open :
    ∃ U : ℕ → Set Tape, (∀ n, IsOpen (U n)) ∧
      {x : Tape | grid (ones x)} = ⋂ n, U n := by
  refine ⟨fun n => {x : Tape | ∃ H, n < H ∧ fixed (ones x) H},?_,?_⟩
  · intro n
    rw [isOpen_iff_forall_mem_open]
    rintro x ⟨H,hH,F,r,m,u,v,hs,sz,hp,hg,hc,ht⟩
    exact ⟨_,fun _ hy => ⟨H,hH,F,r,m,u,v,hy,sz,hp,hg,hc,ht⟩,sample_open F H,hs⟩
  · ext x
    simp [grid]

end
end Erdos332.Overlap

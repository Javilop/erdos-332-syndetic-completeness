import HallModel

/-! A cover gives a failure with no common positive distance, for every choice of lists. -/
namespace Erdos332.Quota.Hall
open Finset Erase
open scoped Classical
set_option autoImplicit false

variable {ι : Type*} {k s d : ℕ} {P : Finset ℕ} {p q : ι → ℕ} {U : ι → Set ℕ}

theorem twin (hs : edge P s) (hd : 0 < d)
    (hu : ∀ i, light P (U i) (p i) (q i)) (i : ι) :
    light {0,d} (liftMask P s (U i)) (p i) (q i) := by
  obtain ⟨x,hx,y,hy,hxy,he⟩ := redirected hs d
  let f (z : ℕ) := if z = x then 0 else d
  have heq : ({x,y} : Finset ℕ).image f = {0,d} := by simp [f,hxy.ne']
  have hp : ({x,y} : Finset ℕ) ⊆ P := by
    intro z hz
    rcases mem_insert.mp hz with h|h
    · exact h.symm ▸ hx
    rw [mem_singleton.mp h]
    exact hy
  have two {a b : ℕ} (ha : a ∈ ({x,y} : Finset ℕ)) (hb : b ∈ ({x,y} : Finset ℕ))
      (hlt : a < b) : a = x ∧ b = y := by
    simp only [mem_insert,mem_singleton] at ha hb
    omega
  have hf : StrictMonoOn f ({x,y} : Finset ℕ) := by
    intro a ha b hb h
    obtain ⟨rfl,rfl⟩ := two ha hb h
    simpa [f,h.ne'] using hd
  rw [← heq]
  apply light_image (light_sub (hu i) hp) hf
  intro a ha b hb h hv
  obtain ⟨h1,h2⟩ := two ha hb h
  rw [h1,h2,he]
  have hx' := hv.2
  simpa only [h1,h2,f,ite_eq_right hxy.ne',ite_eq_left rfl,Nat.sub_zero] using hx'

theorem all_differences (hs : edge P s) (hk : 2 ≤ k)
    (hu : ∀ i, light P (U i) (p i) (q i)) :
    D_A (filtered k (fun i => liftMask P s (U i)) p q) = Set.univ := by
  let A := filtered k (fun i => liftMask P s (U i)) p q
  have hpos (d : ℕ) (hd : 0 < d) : (d : ℤ) ∈ D_A A := by
    apply (mem_iff _ _).mpr
    intro u
    have hc : ({0,d} : Finset ℕ).card ≤ 2 := by simpa using (card_insert_le 0 ({d} : Finset ℕ))
    obtain ⟨v,hv⟩ := filtered_copies (Or.inr hc) (hc.trans hk) (twin hs hd hu) u
    have h1 := hv (v+d) (mem_image.mpr ⟨d,by simp,rfl⟩)
    have h2 := hv v (mem_image.mpr ⟨0,by simp,by simp⟩)
    exact ⟨_,_,h1.1,h2.1,h1.2,h2.2,by omega⟩
  apply Set.eq_univ_of_forall
  intro z
  rcases lt_trichotomy z 0 with h|h|h
  · rw [show z = -(((-z).toNat : ℕ) : ℤ) by omega]
    exact symmetry _ (hpos _ (by omega))
  · rw [h]
    exact width_zero (hpos 1 (by decide))
  rw [← Int.toNat_of_nonneg h.le]
  exact hpos _ (by omega)

def defeated (A : Set ℕ) (p q : ι → ℕ) :=
  ∀ E : ι → ℕ → ℕ, (∀ i, valid (E i) A) →
    ∃ X : ι → Set ℕ, (∀ i, X i ⊆ Set.range (E i) ∧ above (E i) (p i) (q i) (X i)) ∧
      ∀ d : ℕ, 0 < d → ∃ i, (d : ℤ) ∉ D_A (X i)

theorem defeat (hk : 2 ≤ k) (hq : ∀ i, 0 < q i) (hn : ¬barrier k p q) :
    ∃ A : Set ℕ, zeroBanach A ∧ D_A A = Set.univ ∧ rankAtLeast A k ∧
      ¬rankAtLeast A (k+1) ∧ defeated A p q := by
  unfold barrier at hn
  obtain ⟨P,U,he,hc,hu⟩ := Classical.byContradiction (fun h => hn h)
  obtain ⟨s,hs⟩ := some_edge (show 2 ≤ P.card by omega)
  let V (i : ι) := liftMask P s (U i)
  let A := filtered k V p q
  refine ⟨A,filtered_sparse,all_differences hs hk hu,filtered_rank he hk hu s,?_,?_⟩
  · intro h
    apply model_upper (by omega : 0 < k)
    intro T ht hf
    obtain ⟨H,hh⟩ := h T ht hf
    refine ⟨H,fun u => ?_⟩
    obtain ⟨X,hx,hl,hcard⟩ := hh u
    exact ⟨X,fun x hh' => ⟨filtered_sub (hx x hh').1,(hx x hh').2⟩,hl,hcard⟩
  intro E hE
  have hp (i : ι) : positive (V i) := fun _ h => h.1
  choose X hx using fun i => witness (hE i).1 (hE i).2 (hp i) (hq i)
    (filtered_low (V := V) (p := p) (q := q) (by omega : 0 < k) i)
  refine ⟨X,fun i => ⟨(hx i).1,(hx i).2.1⟩,fun d hd => ?_⟩
  obtain ⟨x,h1,y,h2,hxy,heq⟩ := redirected hs d
  obtain ⟨i,hi⟩ := hc x h1 y h2 hxy
  exact ⟨i,(hx i).2.2 d ⟨hd,heq ▸ hi⟩⟩

end Erdos332.Quota.Hall

import EraseWindow

/-! One and the same sampler attains the optimal common width and all set-dependent thresholds. -/
namespace Erdos332.Quota.Erase
open Finset
open scoped Classical
set_option autoImplicit false

variable {A X : Set ℕ} {e : ℕ → ℕ} {p q m d : ℕ}

theorem pairs (hd : 0 < d) (hD : (d : ℤ) ∈ D_A A) : available A 2 {d} := by
  intro u
  obtain ⟨y,x,hy,hx,h1,h2,he⟩ := (mem_iff _ _).mp hD u
  have hxy : x < y := by omega
  have hc : ({x,y} : Finset ℕ).card = 2 := by simp [hxy.ne]
  refine ⟨{x,y},?_,hc,Or.inr hc.le,press_clique (s := d) ?_ hc⟩
  · intro z hz
    simp only [mem_insert,mem_singleton] at hz
    rcases hz with rfl|rfl
    · exact ⟨hx,h2⟩
    exact ⟨hy,h1⟩
  intro a ha b hb hab
  simp only [mem_insert,mem_singleton] at ha hb
  rw [show b-a = d by omega]
  exact ⟨le_rfl,mem_singleton_self _⟩

theorem preserves (ha : cofinal A) (g : ℕ → ℕ)
    (hx : above (sample g A) 1 2 X) (hd : 0 < d) (hD : (d : ℤ) ∈ D_A A) :
    (d : ℤ) ∈ D_A X := by
  by_contra hn
  obtain ⟨c,_,N,hN⟩ := hx
  have hm : avoids X {d} := fun a h => (show a = d from h).symm ▸ hn
  obtain ⟨u,hcut⟩ := cutoff hm d
  obtain ⟨t,ht,he,hf⟩ := later (by decide : 0 < 2) {d} (u+c*2+N)
  have hreq : available A (size t) (mask t) := by rw [he,hf];exact pairs hd hD
  have hs : (↑(mask t) : Set ℕ) ⊆ {d} := by simp [hf]
  have hsup : (mask t).sup id = d := by simp [hf]
  have h1 := finite_block ha g hreq hs (by rw [hsup];exact hcut) (by omega : u ≤ t)
  rw [he] at h1
  have h2 := hN (prior (t+1)) (le_trans (by omega : N ≤ t+1) (prior_strict.id_le _))
  rw [prior_succ] at h2 h1
  exact squeeze (t := t) (by decide : 0 < 2) (by omega) (by omega)
    (by unfold lengthAt;rw [he]) h2 h1

theorem full_above (hp : p < q) (h : Set.range e ⊆ A) : above e p q A := by
  have hall (i : ℕ) : i ∈ e ⁻¹' A := h ⟨_,rfl⟩
  refine ⟨1,by decide,0,fun n _ => ?_⟩
  have he : hits (e ⁻¹' A) n = n := by simp [hits,hall]
  rw [he,one_mul,one_mul]
  exact Nat.mul_le_mul_right _ hp

theorem halve (hq : 0 < q) (h : q ≤ 2*p) (hh : above e p q X) : above e 1 2 X := by
  obtain ⟨c,hc,N,hN⟩ := hh
  have hp : 0 < p := by omega
  refine ⟨c*p,Nat.mul_pos hc hp,N,fun n hn => ?_⟩
  rw [Nat.mul_one]
  exact le_trans (hN n hn) (Nat.mul_le_mul_right _ (by nlinarith only [Nat.mul_le_mul_left c h]))

theorem preserve_width (ha : cofinal A) (g : ℕ → ℕ) (hm : 0 < m)
    (hw : exactWidth A m) (hh : above (sample g A) 1 2 X) : exactWidth X m := by
  apply (unsigned hm).mpr
  intro z hz
  obtain ⟨d,hD,hl,hr⟩ := (unsigned hm).mp hw z hz
  exact ⟨d,preserves ha g hh (by omega) hD,hl,hr⟩

theorem common_exact (A : Set ℕ) (hp : p < q) (hm : 0 < m) :
    commonWidth A p q m ↔ q ≤ 2*p ∧ exactWidth A m := by
  constructor
  · rintro ⟨e,he,ha,hs⟩
    refine ⟨?_,hs A (full_above hp ha)⟩
    by_contra hn
    obtain ⟨X,_,hx,hbad⟩ := no_common he hm (lt_of_not_ge hn)
    exact hbad (hs _ hx)
  rintro ⟨h,hw⟩
  have ha := has_sites (rank_two (A := A) ⟨m,hm,hw⟩)
  exact ⟨_,sample_mono ha (fun _ => 0),sample_inside ha _,
    fun _ hx => preserve_width ha _ hm hw (halve (by omega) h hx)⟩

end Erdos332.Quota.Erase

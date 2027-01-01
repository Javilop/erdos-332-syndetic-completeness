import MixMissing

/-! One interval with a repeating period can be placed inside all the pairwise obstructions. -/
namespace Erdos332.DigitUnion
open Erdos332.Radix
open Erdos332.Orbit hiding circle
set_option autoImplicit false

namespace Family
variable {ι : Type} (f : Family ι) {i j : ι} {r n h m : ℕ}

def excludes (S : Finset (ι × ι)) (r z m : ℕ) :=
  ∀ a ∈ S, f.live a.1 a.2 → ∀ e : ℕ, e ≤ m → ∀ q : ℤ,
    ¬f.diff a.1 a.2 ((z:ℤ)+e+f.P r*q)

theorem hole (hm : f.margin j (h+m) n) (bad : ¬ f.coversAt i j n) :
    ∃ a : ℕ, ∀ e : ℕ, e ≤ m → ∀ q : ℤ,
      ¬f.diff i j (((h+f.P n*a:ℕ):ℤ)+e+f.P (n+1)*q) := by
  obtain ⟨d,hd⟩ := f.miss hm bad
  let b : ℤ := f.base n
  have hb : 0 < b := by unfold b;have := f.two n;omega
  have h0 := Int.emod_nonneg d (ne_of_gt hb)
  refine ⟨(d%b).toNat,fun e he q => ?_⟩
  have eq : d%b = d-b*(d/b) := by have := Int.emod_add_mul_ediv d b;omega
  have hw := hd (h+e) (by omega) (q-d/b)
  convert hw using 2
  push_cast
  rw [Int.toNat_of_nonneg h0,eq,P]
  push_cast
  unfold b
  ring

theorem blocked (ht : ∀ i, f.thin i) (bad : ¬ f.passes) (S : Finset (ι × ι)) (m : ℕ) :
    ∃ r h, f.excludes S r h m := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨0,0,fun _ ha => by simp at ha⟩
  | @insert a S _ ih =>
    obtain ⟨r,h,hz⟩ := ih
    by_cases ha : f.live a.1 a.2
    · have h' : ¬Beyond (f.coversAt a.1 a.2) := fun hc => bad ⟨_,_,ha,hc⟩
      obtain ⟨t,ht'⟩ := f.margins (ht a.2) (h+m)
      obtain ⟨n,hn,hN⟩ := not_beyond h' (r+t)
      obtain ⟨v,hv⟩ := f.hole (ht' n (by omega)) hN
      obtain ⟨k,hk⟩ := f.divides (show r ≤ n by omega)
      refine ⟨n+1,h+f.P n*v,?_⟩
      intro b hb hL e he q
      rcases Finset.mem_insert.mp hb with rfl|hs
      · exact hv e he q
      have hh := hz b hs hL e he (k*((v:ℤ)+f.base n*q))
      convert hh using 2
      rw [P,hk];push_cast;ring
    refine ⟨r,h,?_⟩
    intro b hb hL
    rcases Finset.mem_insert.mp hb with rfl|hs
    · exact (ha hL).elim
    exact hz b hs hL

end Family

end Erdos332.DigitUnion

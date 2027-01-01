import MixDead
import MixMissing

/-! The recurring differences are exactly the cross-differences of the live pairs. -/
namespace Erdos332.DigitUnion
open Erdos332.Radix
open Erdos332.Orbit hiding circle
set_option autoImplicit false

namespace Family
variable {ι : Type} (f : Family ι) {i j : ι} {r n h m : ℕ}

theorem late {x q : ℕ} (h : x ∈ (f.part i).cantor)
    (hx : x ≤ n) (hq : q ∈ f.digit i n) : f.P n*q+x ∈ (f.part i).cantor := by
  have ht := (f.part i).initial (x:=x) (n:=n) (by rw [f.sizes];exact lt_of_le_of_lt hx (f.growth _))
  rw [f.split i n]
  exact ⟨q,(f.part i).digit_mem hq,x,ht.mp h,rfl⟩

theorem persist (ha : f.live i j) {d : ℤ} (h : f.diff i j d) : f.across i j d := by
  obtain ⟨x,hx,y,hy,he⟩ := h
  intro N
  obtain ⟨n,hn,q,hq,hi,hj⟩ := ha (x+y+N)
  have := f.growth n
  have := Nat.le_mul_of_pos_right (f.P n) hq
  exact ⟨_,_,f.late hx (by omega) hi,f.late hy (by omega) hj,by omega,by omega,by omega⟩

theorem recurrent_mem {d : ℤ} (h : f.across i j d) : d ∈ D_A f.numbers := by
  apply (mem_iff _ _).mpr
  intro N
  obtain ⟨x,y,hx,hy,hX,hY,he⟩ := h N
  exact ⟨x,y,⟨i,hx⟩,⟨j,hy⟩,hX,hY,he⟩

theorem pick [Fintype ι] {d : ℤ} (h : d ∈ D_A f.numbers) :
    ∃ i j, f.across i j d := by
  by_contra! h'
  choose b hb using fun p : ι × ι => not_forall.mp (h' p.1 p.2)
  obtain ⟨x,y,⟨i,hx⟩,⟨j,hy⟩,hX,hY,he⟩ := (mem_iff _ _).mp h (Finset.univ.sup b)
  have hq : b (i,j) ≤ Finset.univ.sup b := Finset.le_sup (f:=b) (Finset.mem_univ _)
  exact hb (i,j) ⟨x,y,hx,hy,hq.trans hX,hq.trans hY,he⟩

theorem decomposition [Fintype ι] (ht : ∀ i, f.thin i) (d : ℤ) :
    d ∈ D_A f.numbers ↔ ∃ i j, f.live i j ∧ f.diff i j d := by
  constructor
  · intro h
    obtain ⟨i,j,hij⟩ := f.pick h
    obtain ⟨x,y,hx,hy,_,_,he⟩ := hij 0
    exact ⟨i,j,f.active (ht _) (ht _) hij,x,hx,y,hy,he⟩
  rintro ⟨i,j,hi,hj⟩
  exact f.recurrent_mem (f.persist hi hj)

end Family

end Erdos332.DigitUnion

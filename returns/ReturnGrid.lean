import ReturnShear

/-! The two orders of addition fill a fine grid above a rational slope. -/
namespace Erdos332.Returns.Shear
open Set
set_option autoImplicit false
noncomputable section

def base := tor (191841/1000000)
def delta := tor (1/1000000)
def residue (n : ℕ) := ∃ k : ℕ, n=849761+1000000*k

theorem tor_int (m : ℤ) : tor m = 0 :=
  (AddCircle.coe_eq_zero_iff 1).mpr ⟨m,by rw [zsmul_eq_mul,mul_one]⟩

theorem tor_shift (a : ℝ) (m : ℤ) : tor (a+m) = tor a := by
  change tor a + tor m = _
  rw [tor_int,add_zero]

theorem residue_step (m : ℕ) (g : residue m) : m • base = delta := by
  obtain ⟨k,rfl⟩ := g
  let z : ℤ := 163019+191841*k
  change tor ((849761+1000000*k) • ((191841:ℝ)/1000000)) = tor (1/1000000)
  rw [show (849761+1000000*k) • ((191841:ℝ)/1000000) = 1/1000000+(z:ℝ) by
    dsimp [z]; rw [nsmul_eq_mul]; push_cast; ring]
  exact tor_shift _ _

theorem mesh {a : ℝ} (ha : Irrational a) (N : ℕ) (L : ℕ) :
    ∃ z, ∀ i : ℕ, i ≤ L → fiber a (N ≤ ·) (z+i • delta) base := by
  obtain ⟨x,hx⟩ := lift (P:=(N ≤ ·)) ha base N 1 (by decide) (fun n => by omega)
  obtain ⟨y,hy⟩ := lift (P:=residue) ha 0 849761 1000000 (by decide) (fun n => ⟨n,rfl⟩)
  induction L with
  | zero =>
    refine ⟨x,?_⟩
    intro i hi
    simpa [show i=0 by omega] using hx
  | succ k ih =>
    obtain ⟨z,g⟩ := ih
    refine ⟨z+y,?_⟩
    rintro (_|i) le
    · have h := add (R:=(N ≤ ·)) (δ:=0) hy (g 0 (Nat.zero_le _))
        (fun n m _ hm => by omega) (fun _ _ => smul_zero _)
      simpa [add_comm] using h
    · have h := add (R:=(N ≤ ·)) (g i (by omega)) hy
        (fun n m hn _ => by omega) residue_step
      rw [succ_nsmul, show z+y+(i • delta+delta)=z+i • delta+y+delta by abel]
      simpa only [add_zero] using h

theorem grid_hit (z : T) : ∃ i : ℕ, i ≤ 1000000 ∧
    ∃ w ∈ Ioo (992605/1000000:ℝ) (992625/1000000), tor w = z+i • delta := by
  obtain ⟨x,hx⟩ := QuotientAddGroup.mk_surjective z
  change tor x = z at hx
  let v := (992615:ℝ)/1000000-x
  let r := ⌊v⌋
  let k := ⌊1000000*(v-r)⌋
  have l : (r:ℝ) ≤ v := Int.floor_le _
  have u : v < (r:ℝ)+1 := Int.lt_floor_add_one _
  have low : (k:ℝ) ≤ 1000000*(v-r) := Int.floor_le _
  have up : 1000000*(v-r) < (k:ℝ)+1 := Int.lt_floor_add_one _
  have n : (0:ℝ) ≤ k := by
    exact_mod_cast (show 0 ≤ k from Int.floor_nonneg.mpr (by linarith))
  have p : (k:ℝ) < 1000000 := by linarith
  have nn : 0 ≤ k := by exact_mod_cast n
  have pp : k < 1000000 := by exact_mod_cast p
  refine ⟨k.toNat,by omega,x+(k:ℝ)/1000000+r,?_,?_⟩
  · dsimp [v] at up low
    constructor <;> linarith
  · rw [tor_shift,← hx]
    change tor _ = tor (x+k.toNat • ((1:ℝ)/1000000))
    congr 1; rw [nsmul_eq_mul,← Int.cast_natCast,Int.toNat_of_nonneg nn]; ring

end
end Erdos332.Returns.Shear

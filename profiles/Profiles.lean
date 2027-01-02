import Criterion
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Data.Nat.Find
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.GroupTheory.Sylow
import Mathlib.GroupTheory.Index
import Mathlib.Tactic.FieldSimp
import Mathlib.Data.Fintype.Option

/-! A column form of the classical Plotkin bound. All coincidences
are counted, including those of a row with itself. -/
namespace Erdos332.Profiles
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false

abbrev Table := ℕ → ℕ → ℕ

def same (p : ℕ) (w : Table) (i j : ℕ) :=
  ∑ c ∈ range p, if w j c = w i c then 1 else (0 : ℕ)

def load (n p : ℕ) (w : Table) :=
  ∑ i ∈ range n, ∑ j ∈ range n, same p w i j

def Valid (n p : ℕ) (w : Table) :=
  ∀ i < n, ∀ c < p, w i c < p

def Scatter (n p m : ℕ) (w : Table) :=
  (p-m) * load n p w < p * n^2

def Sparse (n p : ℕ) (w : Table) :=
  ∀ i < n, ∀ j < n, i ≠ j → same p w i j ≤ 1

variable {n p m : ℕ} {w : Table}

theorem column (V : Finset ℕ) (f : ℕ → ℕ) (h : ∀ i < n, f i ∈ V) :
    n^2 ≤ V.card * (∑ i ∈ range n, ∑ j ∈ range n, if f j = f i then 1 else (0 : ℕ)) := by
  let z := fun a => ((range n).filter (fun i => f i = a)).card
  have maps : Set.MapsTo f (range n : Finset ℕ) V := fun i hi => h i (mem_range.mp hi)
  have total : ∑ a ∈ V, z a = n :=
    (card_eq_sum_card_fiberwise maps).symm.trans (card_range _)
  have sq : ∑ a ∈ V, (z a)^2 = ∑ i ∈ range n, z (f i) := by
    rw [← sum_fiberwise_of_maps_to maps (fun i => z (f i))]
    refine sum_congr rfl fun a _ => ?_
    have e : (∑ i ∈ (range n).filter (fun i => f i = a), z (f i)) =
        ∑ _i ∈ (range n).filter (fun i => f i = a), z a :=
      sum_congr rfl fun _ hi => congrArg z (mem_filter.mp hi).2
    rw [e, sum_const, nsmul_eq_mul, Nat.cast_id, sq]
  have cs : (∑ a ∈ V, z a)^2 ≤ V.card * ∑ a ∈ V, (z a)^2 := by
    simpa using sum_mul_sq_le_sq_mul_sq V (fun _ => (1:ℕ)) z
  rw [total, sq] at cs
  simpa only [z, card_filter] using cs

theorem interchange (n p : ℕ) (w : Table) :
    load n p w =
      ∑ c ∈ range p, ∑ i ∈ range n, ∑ j ∈ range n,
        if w j c = w i c then 1 else (0 : ℕ) := by
  unfold load same
  rw [sum_comm (s := range p) (t := range n)]
  exact sum_congr rfl fun i _ => sum_comm

theorem hits (v : Valid n p w) (s : Scatter n p m w)
    {r : ℕ} (a : r + m ≤ p) :
    ∃ i < n, ∃ c < p, r ≤ w i c ∧ w i c < r + m := by
  by_contra denial
  have sub : Ico r (r+m) ⊆ range p :=
    fun _ hx => mem_range.mpr (lt_of_lt_of_le (mem_Ico.mp hx).2 a)
  let V := range p \ Ico r (r+m)
  have e : V.card = p-m := by
    unfold V
    rw [card_sdiff_of_subset sub, card_range, Nat.card_Ico]
    omega
  have cc : ∀ c ∈ range p, ∀ i < n, w i c ∈ V := by
    intro c hc i hi
    refine mem_sdiff.mpr ⟨mem_range.mpr (v i hi c (mem_range.mp hc)),fun h => ?_⟩
    exact denial ⟨i,hi,c,mem_range.mp hc,mem_Ico.mp h⟩
  have z := sum_le_sum (s:=range p) (fun c hc => column V (fun i => w i c) (cc c hc))
  rw [sum_const,card_range,nsmul_eq_mul, Nat.cast_id,← mul_sum,e,← interchange] at z
  exact (not_lt_of_ge z) s

theorem sparse_load (h : Sparse n p w) :
    load n p w + n ≤ n*(n+p) := by
  have hi : ∀ i ∈ range n, (∑ j ∈ range n, same p w i j) + 1 ≤ n+p := by
    intro i hi
    have e : ∀ j ∈ range n, same p w i j + (if i = j then 1 else 0) ≤
        1 + (if i = j then p else 0) := by
      intro j hj
      by_cases a : i = j
      · subst j
        simp [same,add_comm]
      · simpa only [ite_eq_right a, Nat.add_zero] using h i (mem_range.mp hi) j (mem_range.mp hj) a
    have u := sum_le_sum e
    simpa only [sum_add_distrib, sum_ite_eq, ite_eq_left hi, sum_const, card_range,
      nsmul_eq_mul, Nat.cast_id, mul_one] using u
  have z := sum_le_sum hi
  simpa only [load,sum_add_distrib,sum_const,card_range,nsmul_eq_mul, Nat.cast_id,mul_one, Nat.mul_add] using z

theorem from_bound (hm : m ≤ p) (hn : 0 < n) (hp : 0 < p)
    (u : load n p w + n ≤ n*(n+p)) (threshold : (p-m)*(p-1) < m*n) :
    Scatter n p m w := by
  have a : load n p w ≤ n*(n+(p-1)) := by
    have e : n*(n+(p-1)) + n = n*(n+p) := by
      conv => rhs; rw [show n+p=n+(p-1)+1 by omega, Nat.mul_succ]
    omega
  have b : (p-m)*(n+(p-1)) < p*n := by
    rw [Nat.mul_add]
    have e : (p-m)*n + m*n = p*n := by rw [← Nat.add_mul,Nat.sub_add_cancel hm]
    omega
  exact lt_of_le_of_lt (Nat.mul_le_mul_left (p-m) a) (by
    convert Nat.mul_lt_mul_of_pos_left b hn using 1 <;> ring)

theorem sparse_scatter (hm : m ≤ p) (hn : 0 < n) (hp : 0 < p)
    (h : Sparse n p w) (threshold : (p-m)*(p-1) < m*n) :
    Scatter n p m w :=
  from_bound hm hn hp (sparse_load h) threshold

end
end Erdos332.Profiles

/-! Reading tables in chronological order, without choosing pairs.
All consecutive gaps no greater than pL in the interval are used. -/
namespace Erdos332.Profiles
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false

def scale (L p : ℕ) := p^5*L
def width (L m : ℕ) := (m+1)*L-1
def Wide (A : Set ℕ) (W : ℕ) :=
  ∀ z : ℤ, ∃ d ∈ D_A A, z ≤ d ∧ d < z+(W:ℤ)

def Entry (A : Set ℕ) (L p x y : ℕ) :=
  scale L p ≤ x ∧ x ∈ A ∧ y ∈ A ∧ x < y ∧ y < scale L (p+1) ∧
  y ≤ x+p*L ∧ ∀ z ∈ A, x < z → y ≤ z

/-- The order relation and last clause require the whole chronological table. -/
def Read (A : Set ℕ) (L n p : ℕ) (w : Table) :=
  Valid n p w ∧ ∃ x y : Table,
    (∀ i < n, ∀ c < p, Entry A L p (x i c) (y i c) ∧
      x i c + w i c * L < y i c ∧ y i c ≤ x i c + w i c * L + L) ∧
    (∀ i < n, ∀ c < p, ∀ j < n, ∀ b < p, i*p+c < j*p+b → x i c < x j b) ∧
    ∀ a b, Entry A L p a b → ∃ i < n, ∃ c < p, a = x i c ∧ b = y i c

def Pass (A : Set ℕ) (L m : ℕ) :=
  0 < L ∧ 0 < m ∧ ∀ t : ℕ, ∃ p ≥ t, ∃ n, ∃ w : Table, Read A L n p w ∧ Scatter n p m w

def Diverse (A : Set ℕ) (L m : ℕ) :=
  0 < L ∧ 0 < m ∧ ∀ t : ℕ, ∃ p ≥ t, ∃ n, ∃ w : Table,
    Read A L n p w ∧ Sparse n p w ∧ (p-m)*(p-1) < m*n

def Sufficient (A : Set ℕ) := ∃ L m, Pass A L m

variable {A : Set ℕ} {n L p m : ℕ} {w : Table}

theorem scale_ge (a : 0 < L) (p : ℕ) : p ≤ scale L p :=
  le_trans (Nat.le_self_pow (by decide : 5 ≠ 0) p) (Nat.le_mul_of_pos_right _ a)

theorem Diverse.pass (d : Diverse A L m) : Pass A L m := by
  refine ⟨d.1,d.2.1,fun t => ?_⟩
  obtain ⟨p,hp,n,w,hw,s,b⟩ := d.2.2 (t+m)
  have hn : n > 0 := by
    by_contra! h
    rw [show n = 0 by omega,mul_zero] at b
    omega
  have := d.2.1
  exact ⟨p,by omega,n,w,hw,sparse_scatter (by omega) hn (by omega) s b⟩

theorem Pass.positive (h : Pass A L m) (t a : ℕ) :
    ∃ x ∈ A, ∃ y ∈ A, t ≤ x ∧ x+a < y ∧ y ≤ x+a+width L m := by
  let r := (a+L-1)/L
  have z : a ≤ r*L ∧ r*L+L ≤ a+(2*L-1) := by
    have e := Nat.mod_add_div' (a+L-1) L
    have b := Nat.mod_lt (a+L-1) h.1
    unfold r
    omega
  obtain ⟨p,hp,n,w,⟨v,x,y,hw,_⟩,s⟩ := h.2.2 (t+r+m)
  obtain ⟨i,hi,c,hc,lo,up⟩ := hits v s (r:=r) (by omega)
  obtain ⟨⟨cut,hx,hy,_⟩,xl,xu⟩ := hw i hi c hc
  have e := Nat.mul_le_mul_right L lo
  have b := Nat.mul_le_mul_right L (Nat.succ_le_of_lt up)
  rw [Nat.succ_mul,Nat.add_mul] at b
  have := scale_ge h.1 p
  refine ⟨_,hx,_,hy,by omega,by omega,?_⟩
  unfold width
  rw [Nat.succ_mul]
  have := h.1
  omega

theorem Pass.windows (h : Pass A L m) (t : ℕ) (z : ℤ) :
    window A (width L m) t z := by
  have a : 0 < m*L := Nat.mul_pos h.2.1 h.1
  have b : 0 < width L m := by
    unfold width
    rw [Nat.succ_mul]
    have := h.1
    omega
  by_cases u : 0 < z
  · obtain ⟨x,hx,y,hy,xn,l,r⟩ := h.positive t (z-1).toNat
    exact ⟨y,x,hy,hx,by omega,xn,by omega,by omega⟩
  by_cases v : z + ((width L m:ℕ):ℤ) ≤ 0
  · obtain ⟨x,hx,y,hy,xn,l,r⟩ := h.positive t (-(z+((width L m:ℕ):ℤ))).toNat
    exact ⟨x,y,hx,hy,xn,by omega,by omega,by omega⟩
  obtain ⟨x,hx,_,_,xn,_⟩ := h.positive t 0
  exact ⟨x,x,hx,hx,xn,xn,by omega,by omega⟩

theorem Pass.wide (h : Pass A L m) : Wide A (width L m) := by
  intro z
  by_contra denial
  have small : ∀ d ∈ Set.Ico z (z+((width L m:ℕ):ℤ)), (witnesses A d).Finite := by
    intro d hd
    by_contra hn
    exact denial ⟨d,hn,hd.1,hd.2⟩
  obtain ⟨B,hB⟩ := (((Set.finite_Ico z _).biUnion small).image Prod.fst).bddAbove
  obtain ⟨x,y,hx,hy,xn,_,lo,hi⟩ := h.windows (B+1) z
  have : x ≤ B := hB ⟨(x,y),Set.mem_biUnion ⟨lo,hi⟩ ⟨hx,hy,rfl⟩,rfl⟩
  omega

theorem bounded (A : Set ℕ) (h : Sufficient A) : HasBoundedGaps (D_A A) := by
  obtain ⟨L,m,d⟩ := h
  have a : 0 < m*L := Nat.mul_pos d.2.1 d.1
  refine ⟨width L m,?_,d.wide⟩
  unfold width
  rw [Nat.succ_mul]
  have := d.1
  omega

end
end Erdos332.Profiles

/-! A realization of arbitrary tables as the full sequence of short
consecutive gaps in the specified intervals. -/
namespace Erdos332.Profiles
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false

abbrev Sizes := ℕ → ℕ
abbrev Script := ℕ → Table

structure Layout (L : ℕ) (N : Sizes) where
  pos : 0 < L
  small : ∀ p, N p ≤ (p-1)^2
  word : Script
  ok : ∀ p, Valid (N p) p (word p)
  jitter : Script
  late : ∀ p i c, 0 < jitter p i c
  soon : ∀ p i c, jitter p i c ≤ L

namespace Layout
variable {L p i c j b : ℕ} {N : Sizes} (F : Layout L N)

def left (p i c : ℕ) := scale L p + 3*(i*p+c)*(p*L)
def right (p i c : ℕ) := left (L:=L) p i c + F.word p i c * L + F.jitter p i c

def output : Set ℕ :=
  {z | ∃ p, ∃ i < N p, ∃ c < p, z = left (L:=L) p i c ∨ z = F.right p i c}

theorem scale_mono {a b : ℕ} (h : a ≤ b) : scale L a ≤ scale L b :=
  Nat.mul_le_mul_right L (Nat.pow_le_pow_left h 5)

theorem low (L p i c : ℕ) : scale L p ≤ left (L:=L) p i c := Nat.le_add_right _ _

theorem jump (p i c : ℕ) :
    left (L:=L) p i c + F.word p i c*L < F.right p i c ∧
    F.right p i c ≤ left (L:=L) p i c + F.word p i c*L + L :=
  ⟨Nat.lt_add_of_pos_right (F.late p i c), Nat.add_le_add_left (F.soon p i c) _⟩

theorem up (p i c : ℕ) : left (L:=L) p i c < F.right p i c :=
  lt_of_le_of_lt (Nat.le_add_right _ _) (F.jump p i c).1

theorem short (hi : i < N p) (hc : c < p) :
    F.right p i c ≤ left (L:=L) p i c + p*L := by
  have v := Nat.mul_le_mul_right L (F.ok p i hi c hc)
  rw [Nat.succ_mul] at v
  have := (F.jump p i c).2
  omega

theorem before (hi : i < N p) (hc : c < p) :
    F.right p i c + p*L < scale L (p+1) := by
  have v : i*p+c < p^3 := by
    have z := F.small p
    have e : (p-1)^2 ≤ p^2 := Nat.pow_le_pow_left (by omega) _
    have a := Nat.mul_le_mul_right p (show i+1 ≤ p^2 by omega)
    rw [Nat.succ_mul, ← pow_succ] at a
    change i*p+p ≤ p^3 at a
    omega
  have d : scale L p + 3*p^3*(p*L) + p*L + p*L < scale L (p+1) := by
    have s : p^5+3*p^4+p+p < (p+1)^5 := by
      nlinarith only [Nat.zero_le (p^4),Nat.zero_le (p^3),Nat.zero_le (p^2),Nat.zero_le p]
    unfold scale
    convert Nat.mul_lt_mul_of_pos_right s F.pos using 1; ring
  have a := Nat.mul_le_mul_right (p*L) (Nat.mul_le_mul_left 3 v.le)
  have e := F.short hi hc
  unfold left at e
  omega

include F in
theorem later (hc : c < p) (h : i*p+c < j*p+b) :
    left (L:=L) p i c + p*L + p*L < left (L:=L) p j b := by
  have q : 0 < p*L := Nat.mul_pos (by omega) F.pos
  have w := Nat.mul_le_mul_right (p*L) (Nat.mul_le_mul_left 3 (Nat.succ_le_of_lt h))
  rw [Nat.succ_eq_add_one,Nat.mul_add,Nat.mul_one,Nat.add_mul] at w
  unfold left
  omega

theorem unique (hc : c < p) (hb : b < p) (h : i*p+c = j*p+b) :
    i = j ∧ c = b := by
  rcases lt_trichotomy i j with u|u|u
  · have := Nat.mul_le_mul_right p (Nat.succ_le_of_lt u)
    rw [Nat.succ_mul] at this
    omega
  · subst j; omega
  · have := Nat.mul_le_mul_right p (Nat.succ_le_of_lt u)
    rw [Nat.succ_mul] at this
    omega

theorem identify {z : ℕ} (hz : z ∈ F.output)
    (lo : scale L p ≤ z) (hi : z < scale L (p+1)) :
    ∃ i < N p, ∃ c < p, z = left (L:=L) p i c ∨ z = F.right p i c := by
  obtain ⟨q,j,hj,b,hb,u⟩ := hz
  have d := low L q j b
  have a := F.up q j b
  have w := F.before hj hb
  rcases lt_trichotomy p q with l|l|l
  · have := scale_mono (L:=L) (show p+1 ≤ q from l)
    omega
  · subst q; exact ⟨j,hj,b,hb,u⟩
  · have := scale_mono (L:=L) (show q+1 ≤ p from l)
    omega

theorem isolate (hi : i < N p) (hc : c < p) {z : ℕ} (hz : z ∈ F.output)
    (lo : left (L:=L) p i c ≤ z) (u : z ≤ F.right p i c + p*L) :
    z = left (L:=L) p i c ∨ z = F.right p i c := by
  obtain ⟨j,hj,b,hb,g⟩ := F.identify hz ((low L p i c).trans lo)
    (lt_of_le_of_lt u (F.before hi hc))
  have a := F.up p j b
  rcases lt_trichotomy (i*p+c) (j*p+b) with l|l|l
  · have lt1 := F.later hc l
    have := F.short hi hc
    omega
  · obtain ⟨rfl,rfl⟩ := unique hc hb l
    exact g
  · have lt1 := F.later hb l
    have := F.short hj hb
    omega

theorem member (hi : i < N p) (hc : c < p) :
    Entry F.output L p (left (L:=L) p i c) (F.right p i c) := by
  have a := F.before hi hc
  refine ⟨low L p i c,⟨p,i,hi,c,hc,.inl rfl⟩,⟨p,i,hi,c,hc,.inr rfl⟩,F.up p i c,
    by omega,F.short hi hc,?_⟩
  intro z hz h
  by_contra! h'
  have := F.isolate hi hc hz h.le (by omega)
  omega

theorem read (p : ℕ) : Read F.output L (N p) p (F.word p) := by
  refine ⟨F.ok p,left (L:=L) p,F.right p,fun i hi c hc => ⟨F.member hi hc,F.jump p i c⟩,
    fun _ _ _ hc _ _ _ _ h => ?_,?_⟩
  · exact lt_of_le_of_lt (le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)) (F.later hc h)
  rintro a b ⟨lo,ha,hb,h,up',short',next⟩
  obtain ⟨i,hi,c,hc,u⟩ := F.identify ha lo (h.trans up')
  have := F.up p i c
  have s := F.isolate hi hc hb (by omega) (by omega)
  exact ⟨i,hi,c,hc,by omega⟩

theorem late_pair {d : ℤ} (hd : d ∈ D_A F.output) (pos : 0 < d) (t : ℕ) :
    ∃ p ≥ t, ∃ i < N p, ∃ c < p, d = (F.word p i c * L + F.jitter p i c : ℕ) := by
  let k := t + d.toNat + 1
  obtain ⟨y,x,hy,⟨p,i,hi,c,hc,e⟩,_,hx,eq⟩ := (mem_iff _ _).mp hd (scale L k)
  have u := F.up p i c
  have l : k ≤ p := by
    by_contra! b
    have := scale_mono (L:=L) (show p+1 ≤ k from b)
    have := F.before hi hc
    omega
  have v := Nat.le_mul_of_pos_right p F.pos
  have h := F.isolate hi hc hy (by omega) (by omega)
  have er : F.right p i c = left (L:=L) p i c + F.word p i c*L + F.jitter p i c := rfl
  exact ⟨p,by omega,i,hi,c,hc,by omega⟩

end Layout
end
end Erdos332.Profiles

namespace Erdos332.Profiles
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false

def Exact (n p : ℕ) (w : Table) :=
  ∀ i < n, ∀ j < n, i ≠ j → same p w i j = 1

def DyadicSize (N : Sizes) :=
  (∀ p, N p ≤ (p-1)^2) ∧ (∀ p, 0 < N p → ∃ h : ℕ, h ≠ 0 ∧ p = 2^h + 1)

def Rate (N : Sizes) :=
  ∃ C : ℕ, ∀ t : ℕ, ∃ p ≥ t, 0 < N p ∧ (p-1)^2 ≤ C*N p

def Realizes (A : Set ℕ) (L : ℕ) (N : Sizes) :=
  ∀ p, 0 < N p → ∃ w : Table, Read A L (N p) p w ∧ Exact (N p) p w

def Ceiling (p n m : ℕ) :=
  (∃ h : ℕ, m = 2^h) ∧ m ≤ p-1 ∧ m*n ≤ (p-m)*(p-1)

def maxHoles (p n : ℕ) : ℕ := Nat.findGreatest (Ceiling p n) p

variable {N : Sizes} {L p n m : ℕ} {w : Table} {A : Set ℕ}

theorem exact_sparse (h : Exact n p w) : Sparse n p w :=
  fun i hi j hj ne => (h i hi j hj ne).le

theorem sufficient_rate (h : Rate N) (l : 0 < L)
    (a : Realizes A L N) : Sufficient A := by
  obtain ⟨C,h⟩ := h
  refine ⟨L,C+1,Diverse.pass ⟨l,by omega,?_⟩⟩
  intro t
  obtain ⟨p,hp,z,c⟩ := h t
  obtain ⟨w,r,s⟩ := a p z
  refine ⟨p,hp,N p,w,r,exact_sparse s,?_⟩
  have b := Nat.mul_le_mul_right (p-1) (show p-(C+1) ≤ p-1 by omega)
  rw [← sq] at b
  rw [Nat.succ_mul]
  omega

theorem has_ceiling (hp : 2 ≤ p) (b : n ≤ (p-1)^2) :
    Ceiling p n (maxHoles p n) := by
  have e : Ceiling p n 1 := by
    refine ⟨⟨0,rfl⟩,by omega,?_⟩
    simpa only [one_mul,sq] using b
  exact Nat.findGreatest_spec (by omega : 1 ≤ p) e

theorem ceiling_grows (h : ¬ Rate N) (d : ℕ) :
    ∃ t, ∀ p ≥ t, d ≤ maxHoles p (N p) := by
  unfold Rate at h
  push Not at h
  let m := 2^d
  have md : d < m := Nat.lt_two_pow_self
  obtain ⟨t,z⟩ := h (2*m)
  refine ⟨t+2*m+1,?_⟩
  intro p hp
  have b : m*N p ≤ (p-m)*(p-1) := by
    by_cases v : 0 < N p
    · have r := z p (by omega) v
      have u := Nat.mul_le_mul_right (p-1) (show p-1 ≤ 2*(p-m) by omega)
      rw [← sq, Nat.mul_assoc] at u
      rw [Nat.mul_assoc] at r
      omega
    · rw [show N p = 0 by omega,mul_zero]
      exact Nat.zero_le _
  exact md.le.trans (Nat.le_findGreatest (by omega : m ≤ p)
    (show Ceiling p (N p) m from ⟨⟨d,rfl⟩,by omega,b⟩))

theorem no_tail (F : Layout L N)
    (z : ∀ d : ℕ, ∃ t, ∀ p ≥ t, ∀ i < N p, ∀ c < p, d ≤ F.word p i c) :
    ∀ d ∈ D_A F.output, d = (0 : ℤ) := by
  have no_pos (d : ℤ) (hd : d ∈ D_A F.output) (v : 0 < d) : False := by
    obtain ⟨t,u⟩ := z d.toNat
    obtain ⟨p,hp,i,hi,c,hc,e⟩ := F.late_pair hd v t
    have d1 := u p hp i hi c hc
    have d2 := Nat.le_mul_of_pos_right (F.word p i c) F.pos
    have d3 := F.late p i c
    omega
  intro d hd
  rcases lt_trichotomy d 0 with l|l|l
  · have v : -d ∈ D_A F.output := by
      apply (mem_iff _ _).mpr
      intro t
      obtain ⟨x,y,hx,hy,u,w,r⟩ := (mem_iff _ _).mp hd t
      exact ⟨y,x,hy,hx,w,u,by omega⟩
    exact (no_pos _ v (by omega)).elim
  · exact l
  · exact (no_pos _ hd l).elim

end
end Erdos332.Profiles

/-! Classical Denniston arcs, in affine coordinates. -/
namespace Erdos332.Profiles.Arc
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false

variable {K : Type} [Field K] [Fintype K] [CharP K 2]

def form (a : K) (z : K × K) := z.1^2 + z.1*z.2 + a*z.2^2

def Aniso (a : K) := ∀ z, form a z = 0 → z = (0,0)

theorem available (K : Type) [Field K] [Fintype K] [CharP K 2] :
    ∃ a : K, Aniso a := by
  let f := fun x : K => x^2+x
  have n : ¬ Function.Surjective f := by
    intro h
    have e : f 0 = f 1 := by simp [f, CharTwo.add_self_eq_zero]
    exact zero_ne_one (Finite.injective_iff_surjective.mpr h e)
  unfold Function.Surjective at n
  push Not at n
  obtain ⟨a,ha⟩ := n
  refine ⟨a, ?_⟩
  rintro ⟨x,y⟩ h
  change x^2 + x*y + a*y^2 = 0 at h
  by_cases z : y = 0
  · subst y
    simp at h
    simp [h]
  · have e := (CharTwo.add_eq_zero.mp h)
    exfalso
    apply ha (x/y)
    unfold f
    field_simp
    linear_combination e

theorem sq_bijective (K : Type) [Field K] [Fintype K] [CharP K 2] :
    Function.Bijective (fun t : K => t^2) := by
  have e : Function.Injective (fun t : K => t^2) := by
    intro x y h
    apply CharTwo.add_eq_zero.mp
    have s : (x+y)^2=0 := by
      rw [CharTwo.add_sq,CharTwo.add_eq_zero]
      exact h
    simpa using s
  exact ⟨e,Finite.surjective_of_injective e⟩

omit [CharP K 2] in
theorem kernel (T : K →+ K) (H : AddSubgroup K) :
    Nat.card H ≤ Nat.card ((QuotientAddGroup.mk' H).comp T).ker := by
  let u := (QuotientAddGroup.mk' H).comp T
  have v : Nat.card u.range ≤ Nat.card (K ⧸ H) := by
    let _ := Fintype.ofFinite (K ⧸ H)
    let _ := Fintype.ofFinite u.range
    rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card]
    exact Fintype.card_le_of_injective (fun t : u.range => t.val) Subtype.val_injective
  apply Nat.le_of_mul_le_mul_left _ (Nat.card_pos (α:=K ⧸ H))
  rw [← H.card_eq_card_quotient_mul_card_addSubgroup,← AddSubgroup.card_ker_mul_card_range u]
  rw [mul_comm (Nat.card (K ⧸ H))]
  exact Nat.mul_le_mul_left _ v

omit [CharP K 2] in
theorem subgroup {r h : ℕ} (size : Nat.card K = 2^h) (small : r ≤ h) :
    ∃ H : AddSubgroup K, Nat.card H = 2^r := by
  have dv : 2^r ∣ Nat.card (Multiplicative K) := by
    change 2^r ∣ Nat.card K
    rw [size]
    exact pow_dvd_pow _ small
  obtain ⟨H,d⟩ := Sylow.exists_subgroup_card_pow_prime 2 dv
  exact ⟨H.toAddSubgroup,d⟩

end
end Erdos332.Profiles.Arc

namespace Erdos332.Profiles.Arc
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false

variable {K : Type} [Field K]

def eval (j : Option K) (z : K × K) : K :=
  match j with
  | none => z.1
  | some t => z.2 - t*z.1

def line (j : Option K) (z : K × K) (s : K) : K × K :=
  match j with
  | none => (z.1,z.2+s)
  | some t => (z.1+s,z.2+t*s)

theorem line_inj (j : Option K) (z : K × K) : Function.Injective (line j z) := by
  intro u v h
  cases j <;> simp [line] at h
  · exact h
  · exact h.1

theorem on_line (j : Option K) (z : K × K) (s : K) :
    eval j (line j z s) = eval j z := by
  cases j
  · rfl
  · simp only [line,eval]; ring

theorem once (z y : K × K) (ne : z ≠ y) :
    ∃! j, eval j z = eval j y := by
  by_cases a : z.1 = y.1
  · refine ⟨none,a,?_⟩
    rintro (_|t) h
    · rfl
    · exact (ne (Prod.ext a (by simpa [eval,a] using h))).elim
  · have b : z.1 - y.1 ≠ 0 := sub_ne_zero.mpr a
    have e (t : K) : eval (some t) z = eval (some t) y ↔
        t = (z.2 - y.2)/(z.1-y.1) := by
      rw [eq_div_iff b]
      simp only [eval]
      constructor <;> intro h <;> linear_combination -h
    refine ⟨some ((z.2-y.2)/(z.1-y.1)),(e _).mpr rfl,?_⟩
    rintro (_|t) h
    · exact (a h).elim
    · exact congrArg some ((e _).mp h)

variable [CharP K 2]
def shift (a : K) (j : Option K) (z : K × K) : K →+ K where
  toFun s := form a (line j z s) - form a z
  map_zero' := by cases j <;> simp [form,line]
  map_add' x y := by
    cases j <;> simp only [form,line,CharTwo.add_sq, mul_add] <;> ring_nf
    simp only [show (2:K)=0 by exact CharP.cast_eq_zero K 2,mul_zero,add_zero]

variable [Fintype K]

def cloud (a : K) (H : AddSubgroup K) :=
  univ.filter (fun z : K × K => form a z ∈ H)

omit [CharP K 2] in
theorem at_origin (a : K) (H : AddSubgroup K) : (0,0) ∈ cloud a H := by
  exact mem_filter.mpr ⟨mem_univ _,by simpa only [form,zero_pow (by decide : 2 ≠ 0),zero_mul,mul_zero,zero_add] using H.zero_mem⟩

theorem line_low (a : K) (H : AddSubgroup K) (j : Option K)
    {z : K × K} (hz : z ∈ cloud a H) :
    Nat.card H ≤ ((cloud a H).filter (fun y => eval j y = eval j z)).card := by
  let T := shift a j z
  let U := ((QuotientAddGroup.mk' H).comp T).ker
  have t := kernel T H
  change Nat.card H ≤ Nat.card U at t
  let S := (cloud a H).filter (fun y => eval j y = eval j z)
  have f (x : U) : line j z x.val ∈ S := by
    have e : T x.val ∈ H := by
      rw [← QuotientAddGroup.eq_zero_iff]
      exact x.property
    have u := H.add_mem e (mem_filter.mp hz).2
    change form a (line j z x.val) - form a z + form a z ∈ H at u
    rw [sub_add_cancel] at u
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,u⟩,on_line _ _ _⟩
  let g : U → S := fun x => ⟨_,f x⟩
  have inj : Function.Injective g := fun _ _ h =>
    Subtype.ext (line_inj j z (congrArg Subtype.val h))
  have r := Fintype.card_le_of_injective g inj
  rw [Fintype.card_coe] at r
  rw [Nat.card_eq_fintype_card (α:=↥U)] at t
  exact t.trans r

end
end Erdos332.Profiles.Arc

namespace Erdos332.Profiles.Arc
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false

variable {K : Type} [Field K] [Fintype K] [CharP K 2] {a : K}

theorem at_zero (h : Aniso a) (j : Option K) {x y : K × K}
    (hx : eval j x = eval j (0,0)) (hy : eval j y = eval j (0,0))
    (e : form a x = form a y) : x = y := by
  obtain ⟨x,u⟩ := x
  obtain ⟨y,v⟩ := y
  have sq := (sq_bijective K).1
  cases j with
  | none =>
    change x = 0 at hx
    change y = 0 at hy
    subst x y
    have d : a ≠ 0 := by
      intro ha
      have z := h (0,1) (by simp [form,ha])
      simp at z
    have e' : a*u^2 = a*v^2 := by simpa [form] using e
    exact Prod.ext rfl (sq (mul_left_cancel₀ d e'))
  | some t =>
    have u' : u = t*x := sub_eq_zero.mp (by simpa [eval] using hx)
    have v' : v = t*y := sub_eq_zero.mp (by simpa [eval] using hy)
    subst u v
    have d : 1+t+a*t^2 ≠ 0 := by
      intro he
      have z := h (1,t) (by simpa [form] using he)
      simp at z
    have s (r : K) : form a (r,t*r) = (1+t+a*t^2)*r^2 := by
      simp only [form]; ring
    rw [s,s] at e
    have := sq (mul_left_cancel₀ d e)
    rw [this]

theorem line_exact (h : Aniso a) (H : AddSubgroup K) (j : Option K) :
    ((cloud a H).filter (fun y => eval j y = eval j (0,0))).card = Nat.card H := by
  let S := (cloud a H).filter (fun y => eval j y = eval j (0,0))
  apply le_antisymm _ (line_low a H j (at_origin a H))
  let f : S → H := fun z => ⟨form a z.val,(mem_filter.mp (mem_filter.mp z.property).1).2⟩
  have inj : Function.Injective f := by
    intro x y he
    exact Subtype.ext (at_zero h j (mem_filter.mp x.property).2
      (mem_filter.mp y.property).2 (congrArg Subtype.val he))
  have b := Fintype.card_le_of_injective f inj
  rw [Fintype.card_coe] at b
  rw [Nat.card_eq_fintype_card]
  exact b

theorem size (h : Aniso a) (H : AddSubgroup K) :
    (cloud a H).card + Fintype.card K = (Fintype.card K + 1)*Nat.card H := by
  have hit (z : K × K) :
      (∑ j : Option K, if eval j z = eval j (0,0) then 1 else (0 : ℕ)) =
      1 + (if z = (0,0) then Fintype.card K else 0) := by
    by_cases hz : z = (0,0)
    · subst z; simp [add_comm]
    · have r := (Fintype.existsUnique_iff_card_one
        (fun j => eval j z = eval j (0,0))).mp (once z (0,0) hz)
      simpa only [ite_eq_right hz, Nat.add_zero,card_filter] using r
  have eq := sum_congr (s₁:=univ) rfl (fun j _ => line_exact h H j)
  simp only [card_filter] at eq
  rw [sum_comm] at eq
  simp only [hit,sum_add_distrib,sum_const,nsmul_eq_mul,Nat.cast_id,mul_one,
    sum_ite_eq',ite_eq_left (at_origin a H),card_univ,Fintype.card_option] at eq
  exact eq

theorem num_symbols (a : K) (H : AddSubgroup K) (j : Option K) :
    ((cloud a H).image (eval j)).card * Nat.card H ≤ (cloud a H).card := by
  let S := cloud a H
  have u : ∀ b ∈ S.image (eval j),
      Nat.card H ≤ (S.filter fun z => eval j z = b).card := by
    intro b hb
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hb
    exact line_low a H j hz
  have d := sum_le_sum u
  rw [sum_const,nsmul_eq_mul,Nat.cast_id,← card_eq_sum_card_image] at d
  exact d

end
end Erdos332.Profiles.Arc

namespace Erdos332.Profiles
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false

def Avoid (p n m : ℕ) :=
  ∃ w : Table, Valid n p w ∧ Exact n p w ∧
    ∀ i < n, ∀ c < p, m ≤ w i c

namespace Arc
variable {K : Type} [Field K] [Fintype K] {p n m : ℕ}

theorem order {α : Type} [Fintype α] (x : α) (h : n ≤ Fintype.card α) :
    ∃ f : ℕ → α, ∀ i < n, ∀ j < n, i ≠ j → f i ≠ f j := by
  let e := Fintype.equivFin α
  refine ⟨fun i => if a : i < n then e.symm ⟨i,lt_of_lt_of_le a h⟩ else x,?_⟩
  intro i hi j hj ne he
  simp only [dite_eq_left hi,dite_eq_left hj] at he
  exact ne (congrArg Fin.val (e.symm.injective he))

omit [Field K] in
theorem list_dirs (h : Fintype.card K + 1 = p) :
    ∃ g : ℕ → Option K, ∀ j, ∃ c ∈ range p, g c = j ∧
      ∀ d ∈ range p, g d = j → d = c := by
  let e := (Fintype.equivFinOfCardEq (α:=Option K) (Fintype.card_option.trans h))
  refine ⟨fun i => if u : i < p then e.symm ⟨i,u⟩ else none,?_⟩
  intro j
  refine ⟨(e j).val,mem_range.mpr (e j).isLt,?_,?_⟩
  · simp only [dite_eq_left (e j).isLt]
    exact e.symm_apply_apply _
  intro d hd r
  simp only [dite_eq_left (mem_range.mp hd)] at r
  exact congrArg Fin.val ((e.symm_apply_eq).mp r)

theorem table (S : Finset (K × K)) (init : (0,0) ∈ S)
    (side : Fintype.card K + 1 = p) (many : n ≤ S.card)
    (bound : ∀ j : Option K, (S.image (eval j)).card + m ≤ p) :
    Avoid p n m := by
  obtain ⟨f,inj⟩ := order (α:=↥S) (n:=n) ⟨(0,0),init⟩ (by simpa using many)
  obtain ⟨g,uniq⟩ := list_dirs side
  let B := fun c => S.image (eval (g c))
  let en := fun c => Fintype.equivFin (↥(B c))
  let letter : ∀ c : ℕ, ℕ → ↥(B c) := fun c i =>
    ⟨eval (g c) (f i),mem_image_of_mem _ (f i).property⟩
  let w : Table := fun i c => m + (en c (letter c i)).val
  have he (c i j : ℕ) : w i c = w j c ↔ eval (g c) (f i) = eval (g c) (f j) := by
    change m+_ = m+_ ↔ (letter c i).val = (letter c j).val
    rw [Nat.add_left_cancel_iff,Fin.val_inj,(en c).injective.eq_iff,Subtype.val_inj]
  refine ⟨w,?_,?_,fun _ _ _ _ => Nat.le_add_right _ _⟩
  · intro i _ c _
    have a := (en c (letter c i)).isLt
    have sz := Fintype.card_coe (B c)
    have d : (B c).card + m ≤ p := bound (g c)
    unfold w
    omega
  · intro i hi j hj h
    obtain ⟨r,rr,ur⟩ := once (f j).val (f i).val
      (fun e => inj j hj i hi (Ne.symm h) (Subtype.ext e))
    obtain ⟨c,hc,gc,uc⟩ := uniq r
    have eq : ((range p).filter (fun d => w j d = w i d)) = {c} := by
      ext d
      rw [mem_filter,mem_singleton,he]
      constructor
      · rintro ⟨hd,hv⟩
        exact uc d hd (ur _ hv)
      · rintro rfl
        exact ⟨hc,gc.symm ▸ rr⟩
    have e := congrArg Finset.card eq
    simpa only [same,card_filter,card_singleton] using e

end Arc
end
end Erdos332.Profiles

namespace Erdos332.Profiles
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false

variable {p n m : ℕ}

theorem arc_bound {K : Type} [Field K] [Fintype K] [CharP K 2]
    (H : AddSubgroup K) (side : Fintype.card K + 1 = p)
    (div : m * Nat.card H = Fintype.card K)
    (step : 0 < m) (le : m*n ≤ (p-m)*(p-1)) :
    Avoid p n m := by
  obtain ⟨a,h⟩ := Arc.available K
  have count := Arc.size h H
  rw [side] at count
  have pos : 0 < Nat.card H := Nat.card_pos
  have many : n ≤ (Arc.cloud a H).card := by
    apply Nat.le_of_mul_le_mul_left _ step
    refine le.trans ?_
    have d : m ≤ p := by
      have := Nat.le_mul_of_pos_right m pos
      omega
    rw [show p-1 = m*Nat.card H by omega, mul_left_comm]
    have x : (p-m)*Nat.card H = (Arc.cloud a H).card := by
      rw [Nat.sub_mul]
      omega
    rw [x]
  apply Arc.table _ (Arc.at_origin a H) side many
  intro j
  have b := Arc.num_symbols a H j
  apply Nat.le_of_mul_le_mul_right _ pos
  rw [Nat.add_mul]
  omega

theorem construct (dy : ∃ h : ℕ, h ≠ 0 ∧ p = 2^h + 1) (c : Ceiling p n m) :
    Avoid p n m := by
  obtain ⟨h,hh,rfl⟩ := dy
  obtain ⟨⟨k,rfl⟩,s,r⟩ := c
  have kh : k ≤ h := by
    by_contra! e
    have := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.succ_le_of_lt e)
    rw [pow_succ] at this
    have : 0 < 2^h := pow_pos (by decide) _
    omega
  let K := GaloisField 2 h
  let _ : Fintype K := Fintype.ofFinite K
  have E : Nat.card K = 2^h := GaloisField.card 2 h hh
  obtain ⟨H,d⟩ := Arc.subgroup E (Nat.sub_le h k)
  have size : Fintype.card K = 2^h := (Nat.card_eq_fintype_card.symm).trans E
  refine arc_bound H (by rw [size]) ?_ (pow_pos (by decide) _) r
  rw [size,d,← pow_add,Nat.add_sub_of_le kh]

theorem exact_threshold (dy : ∃ h : ℕ, h ≠ 0 ∧ p = 2^h + 1)
    (step : ∃ k : ℕ, m = 2^k) (u : m ≤ p-1) :
    Avoid p n m ↔ m*n ≤ (p-m)*(p-1) := by
  refine ⟨?_,fun le => construct dy ⟨step,u,le⟩⟩
  rintro ⟨w,v,e,z⟩
  by_contra! b
  have a : 0 < n := by
    by_contra! h
    rw [show n = 0 by omega,mul_zero] at b
    omega
  have hp : 0 < p := by obtain ⟨h,_,rfl⟩ := dy; exact Nat.succ_pos _
  have s := sparse_scatter (by omega : m ≤ p) a hp (exact_sparse e) b
  obtain ⟨i,hi,j,hj,_,r⟩ := hits v s (by omega : 0 + m ≤ p)
  have := z i hi j hj
  omega

end
end Erdos332.Profiles

namespace Erdos332.Profiles
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false

variable {N : Sizes} {L p n m : ℕ}

theorem DyadicSize.side (h : DyadicSize N) (e : 0 < N p) : 2 ≤ p := by
  obtain ⟨k,_,rfl⟩ := h.2 p e
  have : 0 < 2^k := pow_pos (by decide) _
  omega

theorem DyadicSize.allowed (h : DyadicSize N) (p : ℕ) :
    Avoid p (N p) (maxHoles p (N p)) := by
  by_cases a : 0 < N p
  · exact construct (h.2 p a) (has_ceiling (h.side a) (h.1 _))
  · exact ⟨fun _ _ => 0,fun _ hi => by omega,fun _ hi => by omega,fun _ hi => by omega⟩

theorem make_layout (h : DyadicSize N) (l : 0 < L) :
    ∃ F : Layout L N, (∀ p, Exact (N p) p (F.word p)) ∧
      ∀ p, ∀ i < N p, ∀ c < p, maxHoles p (N p) ≤ F.word p i c := by
  let w : Script := fun p => Classical.choose (h.allowed p)
  have e (p : ℕ) : Valid (N p) p (w p) ∧ Exact (N p) p (w p) ∧
      ∀ i < N p, ∀ c < p, maxHoles p (N p) ≤ w p i c := Classical.choose_spec (h.allowed p)
  exact ⟨⟨l,h.1,w,fun p => (e p).1,fun _ _ _ => 1,fun _ _ _ => by decide,
    fun _ _ _ => l⟩,fun p => (e p).2.1,fun p => (e p).2.2⟩

theorem sparse_example (h : DyadicSize N) (l : 0 < L) (low : ¬ Rate N) :
    ∃ A, Realizes A L N ∧ ∀ d ∈ D_A A, d = (0:ℤ) := by
  obtain ⟨F,u,b⟩ := make_layout h l
  refine ⟨F.output,fun p _ => ⟨F.word p,F.read p,u p⟩,no_tail F ?_⟩
  intro d
  obtain ⟨t,a⟩ := ceiling_grows low d
  exact ⟨t,fun p hp i hi c hc => (a p hp).trans (b p i hi c hc)⟩

/-- Only the number of rows enters the right-to-left test. All
distances on the constructed counterexample are exactly p-1. -/
theorem classification (h : DyadicSize N) (l : 0 < L) :
    (∃ A, Realizes A L N) ∧
    (Rate N ↔ ∀ A, Realizes A L N → HasBoundedGaps (D_A A)) ∧
    (¬ Rate N → ∃ A, Realizes A L N ∧ ∀ d ∈ D_A A, d = (0:ℤ)) := by
  obtain ⟨F,u,_⟩ := make_layout h l
  refine ⟨⟨F.output,fun p _ => ⟨F.word p,F.read p,u p⟩⟩,
    ⟨fun r A a => bounded A (sufficient_rate r l a),?_⟩,sparse_example h l⟩
  intro v
  by_contra nr
  obtain ⟨A,a,z⟩ := sparse_example h l nr
  obtain ⟨M,_,all⟩ := v A a
  obtain ⟨d,hd,dpos,_⟩ := all 1
  have := z d hd
  omega

end
end Erdos332.Profiles

namespace Erdos332.Profiles
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false

variable {N : Sizes} {L p n m : ℕ}

def Crosses (N : Sizes) (m : ℕ) :=
  ∀ t : ℕ, ∃ p ≥ t, (p-m)*(p-1) < m*N p

def Hole (N : Sizes) (L : ℕ) (A : Set ℕ) :=
  ∀ m : ℕ, (∃ h : ℕ, m = 2^h) → ¬Crosses N m →
    ∀ d ∈ D_A A, 1 < d → ((m+2)*L : ℕ) ≤ (d:ℤ)

def move (a x : ℕ) := if x = a then 0 else x

theorem move_iff {a x y : ℕ} (u : a ≤ x) (v : a ≤ y) :
    move a x = move a y ↔ x = y := by
  unfold move
  split_ifs <;> omega

/-- All dyadic obstructions on the same set. -/
theorem witness (h : DyadicSize N) (l : 0 < L) :
    ∃ A, Realizes A L N ∧ Hole N L A := by
  obtain ⟨F,u,b⟩ := make_layout h l
  let w : Script := fun p i c => move (maxHoles p (N p)) (F.word p i c)
  let J : Script := fun p i c => if w p i c = 0 then 1 else L
  have v (p : ℕ) : Valid (N p) p (w p) := by
    intro i hi c hc
    have := F.ok p i hi c hc
    unfold w move
    split <;> omega
  have e (p : ℕ) : Exact (N p) p (w p) := by
    intro i hi j hj ne
    rw [← u p i hi j hj ne]
    unfold same
    refine sum_congr rfl fun c hc => ?_
    have a : w p j c = w p i c ↔ F.word p j c = F.word p i c :=
      move_iff (b p j hj c (mem_range.mp hc)) (b p i hi c (mem_range.mp hc))
    simp only [a]
  let G : Layout L N := ⟨l,h.1,w,v,J, fun _ _ _ => by unfold J; split <;> omega,
    fun _ _ _ => by unfold J; split <;> omega⟩
  refine ⟨G.output,fun p _ => ⟨w p,G.read p,e p⟩,?_⟩
  intro m dy deny d hd a
  unfold Crosses at deny
  push Not at deny
  obtain ⟨t,z⟩ := deny
  obtain ⟨p,hp,i,hi,c,hc,r⟩ := G.late_pair hd (by omega) (t+m+1)
  have he := z p (by omega)
  have s : m ≤ maxHoles p (N p) := Nat.le_findGreatest (by omega : m ≤ p)
    (show Ceiling p (N p) m from ⟨dy,by omega,he⟩)
  have t1 : d = (w p i c * L + J p i c : ℕ) := r
  by_cases zero : w p i c = 0
  · have g : J p i c = 1 := ite_eq_left zero
    rw [g,zero,zero_mul] at t1
    omega
  · have g : J p i c = L := ite_eq_right zero
    rw [g] at t1
    have wgt : m+1 ≤ w p i c := by
      have := b p i hi c hc
      unfold w move at *
      split at zero <;> split <;> omega
    have q := Nat.mul_le_mul_right L wgt
    rw [show m+2 = (m+1)+1 by omega, Nat.succ_mul]
    omega

theorem crosses_wide (h : Crosses N m) (l : 0 < L) (u : 0 < m)
    {A : Set ℕ} (r : Realizes A L N) : Wide A (width L m) := by
  have div : Diverse A L m := by
    refine ⟨l,u,?_⟩
    intro t
    obtain ⟨p,hp,d⟩ := h t
    have z : 0 < N p := by
      by_contra! e
      rw [show N p = 0 by omega,mul_zero] at d
      omega
    obtain ⟨w,a,q⟩ := r p z
    exact ⟨p,hp,_,_,a,exact_sparse q,d⟩
  exact div.pass.wide

theorem obstruction {A : Set ℕ} (h : Hole N L A)
    (dy : ∃ k : ℕ, m = 2^k) (low : ¬ Crosses N m) :
    ∀ w < width L (m+1), ¬ Wide A w := by
  intro w uw ww
  obtain ⟨d,hd,d2,du⟩ := ww 2
  have z := h m dy low d hd (by omega)
  unfold width at uw
  change w < (m+2)*L-1 at uw
  omega

theorem sharp_rate (h : DyadicSize N) (l : 0 < L) :
    ∃ A, Realizes A L N ∧
      ∀ m : ℕ, (∃ k : ℕ, m = 2^k) →
        (Crosses N m ↔ ∀ B, Realizes B L N → Wide B (width L m)) ∧
        (¬Crosses N m → ∀ w < width L (m+1), ¬ Wide A w) := by
  obtain ⟨A,a,z⟩ := witness h l
  refine ⟨A,a,fun m dy => ?_⟩
  have u : 0 < m := by obtain ⟨k,rfl⟩ := dy; exact pow_pos (by decide) k
  refine ⟨⟨fun y _ r => crosses_wide y l u r,?_⟩,fun b => obstruction z dy b⟩
  intro all
  by_contra low
  have r : width L m < width L (m+1) := by
    unfold width
    rw [Nat.succ_mul (m+1) L]
    have : 0 < (m+1)*L := Nat.mul_pos (Nat.succ_pos m) l
    omega
  exact obstruction z dy low _ r (all A a)

end
end Erdos332.Profiles

namespace Erdos332.Profiles
open scoped Classical
noncomputable section
set_option autoImplicit false

def boundary (p : ℕ) :=
  if ∃ h : ℕ, h ≠ 0 ∧ p = 2^h + 1 then (p-2)*(p-1)/2 else 0

def above (p : ℕ) :=
  if ∃ h : ℕ, h ≠ 0 ∧ p = 2^h + 1 then (p-2)*(p-1)/2 + 1 else 0

theorem two_threshold {N : Sizes} {L : ℕ} (u : DyadicSize N) (l : 0 < L)
    (e : Crosses N 2) :
    (∀ A, Realizes A L N → Wide A (3*L-1)) ∧
    ∃ B, Realizes B L N ∧ ∀ w < 3*L-1, ¬ Wide B w := by
  obtain ⟨B,hb,r⟩ := sharp_rate u l
  have v : ¬ Crosses N 1 := by
    intro b
    obtain ⟨p,_,h⟩ := b 1
    rw [one_mul,← sq] at h
    exact (not_lt_of_ge (u.1 p)) h
  exact ⟨fun _ a => crosses_wide e l (by decide) a,B,hb,(r 1 ⟨0,rfl⟩).2 v⟩

theorem above_data : DyadicSize above ∧ Crosses above 2 := by
  have z : DyadicSize above := by
    constructor
    · intro p
      unfold above
      split
      · next h =>
          have hp : 2 ≤ p := by
            obtain ⟨k,_,rfl⟩ := h
            have := Nat.one_le_pow k 2 (by decide)
            omega
          have a := Nat.mul_le_mul_right (p-1) (show p-2 ≤ p-1 by omega)
          rw [← sq] at a
          have d : 1 ≤ (p-1)^2 := Nat.one_le_pow _ _ (by omega)
          omega
      · exact Nat.zero_le _
    · intro p h
      by_contra b
      rw [above,ite_eq_right b] at h
      omega
  refine ⟨z,fun t => ⟨2^(t+1)+1,?_,?_⟩⟩
  · have := Nat.lt_two_pow_self (n:=t+1)
    omega
  · rw [above,ite_eq_left (show ∃ h : ℕ, h ≠ 0 ∧ 2^(t+1)+1 = 2^h+1 from ⟨t+1,by omega,rfl⟩)]
    omega

theorem boundary_data : DyadicSize boundary ∧ ¬ Crosses boundary 2 := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro p
    have := above_data.1.1 p
    unfold above at this
    unfold boundary
    split <;> split at this <;> omega
  · intro p h
    by_contra b
    rw [boundary,ite_eq_right b] at h
    omega
  · intro a
    obtain ⟨p,_,h⟩ := a 1
    unfold boundary at h
    split at h <;> omega

/-- At the threshold the guarantee can fail. The next integer
already forces width 3L-1, with no possible improvement. -/
theorem one_row {L : ℕ} (l : 0 < L) :
    (∃ A, Realizes A L boundary ∧ ∀ w < 4*L-1, ¬ Wide A w) ∧
    (∀ A, Realizes A L above → Wide A (3*L-1)) ∧
    ∃ A, Realizes A L above ∧ ∀ w < 3*L-1, ¬ Wide A w := by
  obtain ⟨B,b,r⟩ := sharp_rate boundary_data.1 l
  exact ⟨⟨B,b,(r 2 ⟨1,rfl⟩).2 boundary_data.2⟩,two_threshold above_data.1 l above_data.2⟩

end
end Erdos332.Profiles

namespace Erdos332
noncomputable section
set_option autoImplicit false

def erdos_332.answer : Set ℕ → Prop := Profiles.Sufficient

theorem erdos_332 (A : Set ℕ) : erdos_332.answer A → HasBoundedGaps (D_A A) :=
  Profiles.bounded A

end
end Erdos332

namespace Erdos332.Profiles
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false

def Active (N : Sizes) := ∀ t, ∃ p ≥ t, 0 < N p

def trade (a b x : ℕ) := if x = a then b else if x = b then a else x

theorem swap_back (a b x : ℕ) : trade a b (trade a b x) = x := by
  unfold trade
  split_ifs <;> omega

theorem all_lags (A : Set ℕ) (h : ∀ t d : ℕ, ∃ x ∈ A, t ≤ x ∧ x+(d+1) ∈ A) :
    D_A A = Set.univ := by
  apply Set.eq_univ_of_forall
  intro z
  apply (mem_iff _ _).mpr
  intro t
  rcases lt_trichotomy z 0 with l|l|l
  · obtain ⟨x,hx,b,y⟩ := h t (-z-1).toNat
    exact ⟨x,_,hx,y,b,by omega,by omega⟩
  · obtain ⟨x,hx,b,_⟩ := h t 0
    exact ⟨x,x,hx,hx,b,b,by omega⟩
  · obtain ⟨x,hx,b,y⟩ := h t (z-1).toNat
    exact ⟨_,x,y,hx,by omega,b,by omega⟩

theorem full {N : Sizes} (d : DyadicSize N) (a : Active N) :
    ∃ A, Realizes A 1 N ∧ D_A A = Set.univ := by
  obtain ⟨F,u,_⟩ := make_layout d (by decide : 0 < 1)
  let w : Script := fun p i c => trade (F.word p 0 c) c (F.word p i c)
  have valid (p : ℕ) : Valid (N p) p (w p) := by
    intro i hi c hc
    have := F.ok p 0 (by omega) c hc
    have := F.ok p i hi c hc
    unfold w trade
    split_ifs <;> omega
  have ex (p : ℕ) : Exact (N p) p (w p) := by
    intro i hi j hj ne
    rw [← u p i hi j hj ne]
    unfold same
    refine sum_congr rfl fun c _ => ?_
    have e : w p j c = w p i c ↔ F.word p j c = F.word p i c := by
      refine ⟨fun h => ?_,fun h => by unfold w; rw [h]⟩
      have := congrArg (trade (F.word p 0 c) c) h
      simpa only [w,swap_back] using this
    simp only [e]
  let G : Layout 1 N := ⟨by decide,d.1,w,valid,fun _ _ _ => 1,
    fun _ _ _ => by decide,fun _ _ _ => by decide⟩
  refine ⟨G.output,fun p _ => ⟨w p,G.read p,ex p⟩,all_lags _ ?_⟩
  intro t r
  obtain ⟨p,hp,z⟩ := a (t+r+1)
  have v : r < p := by omega
  have e : G.right p 0 r = Layout.left (L:=1) p 0 r + (r+1) := by
    change Layout.left (L:=1) p 0 r + w p 0 r * 1 + 1 = _
    simp [w,trade,Nat.add_assoc]
  have b := G.member z v
  exact ⟨_,b.2.1,le_trans (by omega : t ≤ p) ((scale_ge G.pos p).trans
    (Layout.low 1 p 0 r)),e ▸ b.2.2.1⟩

theorem includes_zero {A : Set ℕ} {L : ℕ} {N : Sizes}
    (l : 0 < L) (a : Active N) (r : Realizes A L N) : 0 ∈ D_A A := by
  apply (mem_iff _ _).mpr
  intro t
  obtain ⟨p,hp,z⟩ := a (t+1)
  obtain ⟨_,⟨_,_,_,s,_⟩,_⟩ := r p z
  obtain ⟨⟨b,hx,_⟩,_⟩ := s 0 z 0 (by omega)
  have q := (scale_ge l _).trans b
  exact ⟨_,_,hx,hx,by omega,by omega,by omega⟩

theorem extremes {N : Sizes} (d : DyadicSize N) (a : Active N) (small : ¬ Rate N) :
    (∃ A, Realizes A 1 N ∧ D_A A = {0}) ∧
    (∃ B, Realizes B 1 N ∧ D_A B = Set.univ) := by
  obtain ⟨A,u,v⟩ := sparse_example d (by decide : 0 < 1) small
  refine ⟨⟨A,u,?_⟩,full d a⟩
  exact Set.Subset.antisymm (fun _ x => v _ x)
    (Set.singleton_subset_iff.mpr (includes_zero (by decide) a u))

theorem all_nat :
    D_A Set.univ = Set.univ ∧ ¬ erdos_332.answer Set.univ := by
  refine ⟨all_lags _ (fun t _ => ⟨t,Set.mem_univ _,le_rfl,Set.mem_univ _⟩),?_⟩
  rintro ⟨L,m,d⟩
  obtain ⟨p,hp,n,w,⟨v,x,y,hw,_⟩,s⟩ := d.2.2 (1+m)
  obtain ⟨i,hi,c,hc,b,_⟩ := hits v s hp
  obtain ⟨⟨_,_,_,_,_,_,e⟩,xl,_⟩ := hw i hi c hc
  have u := e (x i c + 1) (Set.mem_univ _) (by omega)
  have r := Nat.mul_pos b d.1
  omega

end
end Erdos332.Profiles

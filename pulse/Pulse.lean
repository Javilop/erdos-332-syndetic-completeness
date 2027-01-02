import Score
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Data.Nat.Prime.Infinite

/-! A collision identity for a phase scan. All sums here are over the
two input lists. No estimate for a specified delay is used. -/
namespace Erdos332.Scan
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false

variable {p : ℕ} [NeZero p]
abbrev Phase (p : ℕ) := ZMod p
abbrev Pair (p : ℕ) := Phase p × Phase p

def balanced (f : Phase p → Phase p) : Prop :=
  ∀ h : Phase p, h ≠ 0 → Function.Bijective (fun u => f (u+h)-f u)

def contacts (B : Finset (Phase p)) : Finset (Pair p) := univ ×ˢ B

abbrev tag (f : Phase p → Phase p) (a : Pair p) := f a.1 - a.2

def count {ι : Type} (S : Finset ι) (g : ι → Phase p) (r : Phase p) :=
  ∑ x ∈ S, if g x = r then 1 else (0 : ℕ)

theorem count_total {ι : Type} (S : Finset ι) (g : ι → Phase p) :
    ∑ r, count S g r = S.card := by
  unfold count
  rw [sum_comm]
  simp

theorem count_sq {ι : Type} (S : Finset ι) (g : ι → Phase p) :
    ∑ r, (count S g r)^2 =
      ∑ a ∈ S, ∑ b ∈ S, if g a = g b then 1 else (0 : ℕ) := by
  simp_rw [pow_two]
  unfold count
  simp_rw [sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro a _
  simp_rw [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro b _
  simp only [ite_mul, one_mul, zero_mul, sum_ite_eq, mem_univ, ↓reduceIte]
  simp [eq_comm]

variable {f : Phase p → Phase p}

theorem square_balanced [Fact p.Prime] (hp : 2 < p) :
    balanced (fun x : Phase p => x^2) := by
  intro h hh
  have two : (2 : ZMod p) ≠ 0 := by
    have := ZMod.val_natCast_of_lt hp
    norm_num at this
    intro ht
    simp [ht] at this
  have hinj : Function.Injective (fun x : Phase p => (x+h)^2-x^2) := by
    intro x y he
    apply mul_left_cancel₀ (mul_ne_zero two hh)
    change (x+h)^2-x^2 = (y+h)^2-y^2 at he
    calc
      2*h*x = (x+h)^2-x^2-h^2 := by ring
      _ = (y+h)^2-y^2-h^2 := by rw [he]
      _ = 2*h*y := by ring
  exact (Finite.injective_iff_bijective).mp hinj

theorem off_diagonal (hf : balanced f) {h : Phase p} (hh : h ≠ 0)
    (v w : Phase p) :
    (∑ z, if f (z+h)-v = f z-w then 1 else (0 : ℕ)) = 1 := by
  obtain ⟨x,hx⟩ := (hf h hh).surjective (v-w)
  have he (z : Phase p) : f (z+h)-v = f z-w ↔ x = z := by
    have heq : f (z+h)-v = f z-w ↔ f (z+h)-f z = v-w := sub_eq_sub_iff_sub_eq_sub
    rw [heq, ← hx]
    exact (hf h hh).injective.eq_iff.trans eq_comm
  simp_rw [he]
  simp

theorem paired (hf : balanced f) (v w : Phase p) :
    (∑ z, ∑ x, if f x-v = f z-w then 1 else (0 : ℕ)) =
    (p-1) + if v=w then p else 0 := by
  have reindex (z : Phase p) :
      (∑ x, if f x-v = f z-w then 1 else (0 : ℕ)) =
      ∑ h, if f (z+h)-v = f z-w then 1 else (0 : ℕ) := by
    symm
    exact Fintype.sum_equiv (Equiv.addLeft z) _ _ (fun h => rfl)
  simp_rw [reindex]
  rw [sum_comm, ← add_sum_erase _ _ (mem_univ (0 : Phase p)), add_comm]
  congr 1
  · have aux : ∀ h ∈ univ.erase (0 : Phase p),
      (∑ z, if f (z+h)-v = f z-w then 1 else (0 : ℕ)) = 1 :=
      fun h t => off_diagonal hf (mem_erase.mp t).1 v w
    rw [sum_const_nat aux]
    simp [card_erase_of_mem, Phase, ZMod.card]
  · by_cases eq : v = w <;> simp [eq, Phase, ZMod.card]

theorem total (B : Finset (Phase p)) : (contacts B).card = p * B.card := by
  simp [contacts, Phase, ZMod.card]

theorem identity (hf : balanced f) (B : Finset (Phase p)) :
    ∑ r, (count (contacts B) (tag f) r)^2 =
      (p-1) * B.card^2 + p * B.card := by
  rw [count_sq]
  simp only [contacts, sum_product, tag]
  rw [sum_comm]
  have aux (w : Phase p) :
      (∑ z, ∑ x, ∑ v ∈ B, if f z-w = f x-v then 1 else (0 : ℕ)) =
         ∑ v ∈ B, ((p-1) + if v=w then p else 0) := by
    conv_lhs => arg 2; ext z; rw [sum_comm]
    rw [sum_comm]
    refine sum_congr rfl (fun v _ => ?_)
    rw [← paired hf v w]
    apply sum_congr rfl
    intro z _
    apply sum_congr rfl
    intro x _
    simp only [eq_comm]
  simp_rw [aux, sum_add_distrib, sum_ite_eq']
  have h : (∑ w ∈ B, if w ∈ B then p else 0) = B.card * p :=
    sum_const_nat fun w hw => by simp [hw]
  rw [h]
  simp only [sum_const, smul_eq_mul]
  ring

end
end Erdos332.Scan

namespace Erdos332.Scan
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false

variable {p : ℕ} [NeZero p] {f : Phase p → Phase p}

/-- Each side uses one list only, including its diagonal. -/
def autocorr (U : Finset (Phase p)) (g : Phase p → Phase p) (h : Phase p) :=
  ∑ x ∈ U, ∑ z ∈ U, if g x-g z=h then 1 else (0 : ℕ)

def mixed (f : Phase p → Phase p) (B : Finset (Phase p)) :=
  ∑ h, autocorr univ f h * autocorr B id h

theorem internal (f : Phase p → Phase p) (B : Finset (Phase p)) :
    ∑ r, (count (contacts B) (tag f) r)^2 = mixed f B := by
  rw [count_sq]
  simp only [contacts, sum_product, tag, mixed, autocorr, id_eq]
  have dot (u v : Phase p) :
      (∑ h, (if u=h then 1 else (0:ℕ)) * (if v=h then 1 else 0)) =
      if u=v then 1 else 0 := by
    simp
  conv_rhs =>
    simp only [sum_mul]
    rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  conv_lhs => rw [sum_comm]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun z _ => ?_
  conv_rhs => simp only [mul_sum];rw [sum_comm]
  refine sum_congr rfl fun v _ => ?_
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun w _ => ?_
  have e : f x-v = f z-w ↔ f x-f z = v-w := sub_eq_sub_iff_sub_eq_sub
  rw [dot]
  simp only [e]

theorem internal_flat (hf : balanced f) (B : Finset (Phase p)) :
    mixed f B + B.card^2 = p*B.card^2+p*B.card := by
  rw [← internal, identity hf]
  have hp : (p-1)+1=p := Nat.sub_add_cancel NeZero.one_le
  nlinarith [congrArg (fun t => t * B.card^2) hp]

end
end Erdos332.Scan

namespace Erdos332.Scan
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false

variable {p : ℕ} [NeZero p] {f : Phase p → Phase p} {a : Pair p}
  {L s i j x y H t : ℕ}

/-- A trigger in slot v, followed by a response at the first positive
tick of the second periodic clock. Only absolute phases are prescribed. -/
def clocks (L : ℕ) (f : Phase p → Phase p) (a : Pair p) (x y : ℕ) :=
  x < y ∧ y ≤ x+p*L ∧ ∃ c q : ℕ,
    x = c+a.2.val*L ∧
    c+((f a.1).val+q*p)*L < y ∧ y ≤ c+((f a.1).val+q*p)*L+L

theorem delay (h : clocks L f a x y) :
    x+(tag f a).val*L < y ∧ y ≤ x+(tag f a).val*L+L := by
  obtain ⟨hl,hu,c,q,e,w,v⟩ := h
  let r := (f a.1).val+q*p
  have low : a.2.val ≤ r := by
    by_contra! no
    have d := Nat.mul_le_mul_right L (Nat.succ_le_of_lt no)
    rw [Nat.succ_mul] at d
    unfold r at d
    omega
  have high : r < a.2.val+p := by
    by_contra! no
    have d := Nat.mul_le_mul_right L no
    rw [Nat.add_mul] at d
    unfold r at d
    omega
  have ce : ((r-a.2.val : ℕ) : Phase p) = tag f a := by
    simp [Nat.cast_sub low, tag, r, Phase]
  have val : (tag f a).val = r-a.2.val := by
    rw [← ce]
    exact ZMod.val_natCast_of_lt (by omega)
  rw [val, Nat.sub_mul]
  have d := Nat.mul_le_mul_right L low
  unfold r at *
  omega

def stride (L : ℕ) := 2*L-1

def slot (L t : ℕ) := (t+L-1)/L

theorem inside (h : 0 < L) (t : ℕ) :
    t ≤ slot L t * L ∧ slot L t * L + L ≤ t+stride L := by
  have eq := Nat.mod_add_div' (t+L-1) L
  have b := Nat.mod_lt (t+L-1) h
  unfold slot stride
  omega

def pick (p L s i : ℕ) : Phase p := ↑(slot L (s+i*stride L))

omit [NeZero p] in
theorem fits (l : 0 < L) (hs : s < stride L) (hp : 2*H+2 ≤ p) (hi : i < H) :
    slot L (s+i*stride L) < p := by
  have a := (inside l (s+i*stride L)).2
  have b := Nat.mul_le_mul_left i (show stride L ≤ 2*L by unfold stride; omega)
  rw [← Nat.mul_assoc] at b
  have c := Nat.mul_le_mul_right L (show i*2+4 ≤ p by omega)
  rw [Nat.add_mul] at c
  have : stride L ≤ 2*L := Nat.sub_le _ _
  by_contra! contra
  have d := Nat.mul_le_mul_right L contra
  omega

omit [NeZero p] in
theorem pick_val (l : 0 < L) (hs : s < stride L) (hp : 2*H+2 ≤ p) (hi : i < H) :
    (pick p L s i).val = slot L (s+i*stride L) :=
  ZMod.val_natCast_of_lt (fits l hs hp hi)

omit [NeZero p] in
theorem pick_inj (l : 0 < L) (hs : s < stride L) (hp : 2*H+2 ≤ p) :
    Set.InjOn (pick p L s) ↑(range H) := by
  intro i hi j hj eq
  have ee := congrArg ZMod.val eq
  rw [pick_val l hs hp (mem_range.mp hi),pick_val l hs hp (mem_range.mp hj)] at ee
  have a := inside l (s+i*stride L)
  have b := inside l (s+j*stride L)
  rw [ee] at a
  rcases lt_trichotomy i j with u|u|u
  · have := Nat.mul_le_mul_right (stride L) (Nat.succ_le_of_lt u)
    rw [Nat.succ_mul] at this
    omega
  · exact u
  · have := Nat.mul_le_mul_right (stride L) (Nat.succ_le_of_lt u)
    rw [Nat.succ_mul] at this
    omega

end
end Erdos332.Scan

/-! A one-sided variance bound can be restricted to any injected labels.
Discarding e occurrences costs at most 2be, even for dependent erasures. -/
namespace Erdos332.Scan
open Finset
open scoped Classical
open Erdos332.Flux
noncomputable section
set_option autoImplicit false

def cost (b x : ℕ) := (b-x)^2

theorem cost_bound (b x : ℕ) :
    cost b x + 2*b*x ≤ x^2+b^2 := by
  unfold cost
  rcases le_total x b with h|h
  · have := Nat.sub_add_cancel h
    nlinarith
  · rw [Nat.sub_eq_zero_of_le h]
    nlinarith [sq_nonneg ((x:ℤ)-(b:ℤ))]

theorem cost_clip (b x : ℕ) :
    cost b x + 2*b*min b x = (min b x)^2+b^2 := by
  unfold cost
  rcases le_total x b with h|h
  · rw [min_eq_right h]
    have := Nat.sub_add_cancel h
    nlinarith
  · rw [Nat.sub_eq_zero_of_le h, min_eq_left h];ring

theorem cost_drop {b x y e : ℕ} (ht : x ≤ y+e) :
    cost b y ≤ cost b x + 2*b*e := by
  unfold cost
  by_cases z : b-y ≤ b-x
  · exact (Nat.pow_le_pow_left z 2).trans (Nat.le_add_right _ _)
  have a : b-y ≤ b-x+e := by omega
  have b1 : b-y+(b-x) ≤ 2*b := by omega
  have u := Nat.mul_le_mul_right (b-y+(b-x)) a
  nlinarith [Nat.mul_le_mul_right e b1]

variable {p : ℕ} [NeZero p] {f : Phase p → Phase p}
  {B : Finset (Phase p)} {k m L H b e : ℕ}

/-- No contact between the two signals is needed to evaluate this
hypothesis. Each signal supplies its own autocorrelation. -/
def regular (f : Phase p → Phase p) (B : Finset (Phase p)) :=
  mixed f B + B.card^2 ≤ p*B.card^2+p*B.card

theorem balanced.regular_for (hf : balanced f) (B : Finset (Phase p)) :
    regular f B := (internal_flat hf B).le

theorem variance_bound (hf : regular f B) :
    (∑ r, cost B.card (count (contacts B) (tag f) r)) + B.card^2 ≤ p*B.card := by
  have v := sum_le_sum (s:=univ) (fun (r : Phase p) _ =>
    cost_bound B.card (count (contacts B) (tag f) r))
  rw [sum_add_distrib, ← mul_sum, count_total, total, sum_add_distrib, internal,
    sum_const, card_univ, smul_eq_mul] at v
  have pc : Fintype.card (Phase p) = p := ZMod.card _
  rw [pc] at v
  unfold regular at hf
  nlinarith only [v,hf]

theorem dispersion {x : ℕ → ℕ} (hk : 0 < k)
    (h : (∑ i ∈ range (k+m), cost b (x i)) + 2*m*(k+m)*b < m*b^2) :
    Dispersed (clip x b) (k+m) m k := by
  let y := clip x b
  let T := mass y (k+m)
  let E := energy y (k+m)
  let V := ∑ i ∈ range (k+m), cost b (x i)
  have eq : V + 2*b*T = E+(k+m)*b^2 := by
    unfold V T E mass energy
    rw [mul_sum, ← sum_add_distrib]
    have co : (k+m)*b^2 = ∑ _i ∈ range (k+m), b^2 := by simp
    rw [co, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => cost_clip b (x i)
  have tb : T ≤ (k+m)*b := by
    simpa [T, mass] using sum_le_card_nsmul (range (k+m)) y b fun i _ => min_le_left b (x i)
  have v : V + 2*m*T < m*b^2 :=
    lt_of_le_of_lt (Nat.add_le_add_left (show 2*m*T ≤ 2*m*(k+m)*b from by
      rw [mul_assoc (2*m)]
      exact Nat.mul_le_mul_left _ tb) V) h
  have q : 2*T*(k*b) ≤ T^2+(k*b)^2 := by nlinarith [sq_nonneg ((T:ℤ)-(k*b:ℤ))]
  unfold Dispersed
  rw [Nat.add_sub_cancel]
  change k*E+2*k*m*T < T^2
  nlinarith only [congrArg (fun z => k*z) eq, Nat.mul_lt_mul_of_pos_left v hk, q]

end
end Erdos332.Scan

namespace Erdos332.Scan
open Finset
open scoped Classical
open Erdos332.Flux
noncomputable section
set_option autoImplicit false

variable {p : ℕ} [NeZero p] {f : Phase p → Phase p}
  {B : Finset (Phase p)} {k m L H b e : ℕ} {S : Finset (Pair p)}

theorem inject_sum {ι : Type} [DecidableEq ι] [Fintype ι] (g : ℕ → ι)
    (inj : Set.InjOn g ↑(range H)) (u : ι → ℕ) :
    (∑ i ∈ range H, u (g i)) ≤ ∑ j, u j := by
  rw [← sum_image inj]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => Nat.zero_le _

omit [NeZero p] in
theorem fibre {ι : Type} (D : Finset ι) (g : ι → Phase p) (j : Phase p) :
    Scan.count D g j = (D.filter fun t => g t = j).card := by
  simp [Scan.count]

theorem slippage (hf : regular f B) (S : Finset (Pair p))
    (g : ℕ → Phase p) (inj : Set.InjOn g ↑(range H)) (x : ℕ → ℕ)
    (reads : ∀ i < H, Scan.count S (tag f) (g i) ≤ x i) :
    (∑ i ∈ range H, cost B.card (x i)) + B.card^2 ≤
      p*B.card + 2*B.card*(contacts B \ S).card := by
  let z := Scan.count (contacts B) (tag f)
  let t := Scan.count (contacts B \ S) (tag f)
  have incl (i : ℕ) (hi : i < H) : z (g i) ≤ x i + t (g i) := by
    have h := reads i hi
    let P (a : Pair p) := tag f a = g i
    have sub : (contacts B).filter P ⊆ S.filter P ∪ (contacts B \ S).filter P := by
      intro a ha
      obtain ⟨u,v⟩ := mem_filter.mp ha
      by_cases w : a ∈ S
      · exact mem_union_left _ (mem_filter.mpr ⟨w,v⟩)
      exact mem_union_right _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨u,w⟩,v⟩)
    rw [fibre] at h
    unfold z t
    rw [fibre, fibre]
    exact (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add_right h _))
  have raw := sum_le_sum (s:=range H) fun i hi =>
    cost_drop (b:=B.card) (incl i (mem_range.mp hi))
  rw [sum_add_distrib, ← mul_sum] at raw
  have one := inject_sum g inj (fun r => cost B.card (z r))
  have two := inject_sum g inj t
  have eq : ∑ r, t r = (contacts B \ S).card := count_total _ _
  rw [eq] at two
  have h : (∑ r, cost B.card (z r)) + B.card^2 ≤ p*B.card := variance_bound hf
  exact (by
    have u := Nat.mul_le_mul_left (2*B.card) two
    omega)

theorem spread (hf : regular f B) (S : Finset (Pair p))
    (g : ℕ → Phase p) (inj : Set.InjOn g ↑(range (k+m))) (x : ℕ → ℕ)
    (reads : ∀ i < k+m, Scan.count S (tag f) (g i) ≤ x i) (hk : 0 < k)
    (budget : p+2*(contacts B \ S).card + 2*m*(k+m) < (m+1)*B.card) :
    Dispersed (clip x B.card) (k+m) m k := by
  have hb : 0 < B.card := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h, mul_zero] at budget
    omega
  apply dispersion hk
  have r := slippage hf S g inj x reads
  have t := Nat.mul_lt_mul_of_pos_right budget hb
  nlinarith only [r,t]

end
end Erdos332.Scan

/-! Transfer from the law of the two scans to the actual component counts.
We allow arbitrary losses of entire frames and arbitrary offsets of the
response inside its tick interval. Earlier data need not be discarded. -/
namespace Erdos332.Scan
open Finset
open scoped Classical
open Erdos332.Flux
noncomputable section
set_option autoImplicit false

structure Frames {p : ℕ} [NeZero p] (K : Finset ℕ) (L : ℕ)
    (f : Phase p → Phase p) (B : Finset (Phase p)) (S : Finset (Pair p)) (x y : Pair p → ℕ) : Prop where
  subset : S ⊆ contacts B
  triggers : ∀ a ∈ S, x a ∈ K
  responses : ∀ a ∈ S, y a ∈ K
  clocksOn : ∀ a ∈ S, clocks L f a (x a) (y a)
  distinct : Set.InjOn x ↑S
  isolated : ∀ a ∈ S, ∀ z ∈ K, x a < z → z ≤ x a+2*(p*L) → z = y a
  spare : (K \ (S.image x ∪ S.image y)).card ≤ B.card

variable {p : ℕ} [NeZero p] {f : Phase p → Phase p} {a : Pair p}
  {L s i j H m k t : ℕ} {S : Finset (Pair p)} {B : Finset (Phase p)}
  {K : Finset ℕ} {x y : Pair p → ℕ}

omit [NeZero p] in
theorem reach (hs : s < stride L) (hp : 2*H+2 ≤ p) (hi : i < H) :
    s+(i+1)*stride L ≤ p*L := by
  have b := Nat.mul_le_mul_right L (show (i+2)*2 ≤ p by omega)
  rw [Nat.mul_assoc, show i+2=(i+1)+1 by omega] at b
  have d := Nat.mul_le_mul_left (i+2) (show stride L ≤ 2*L from Nat.sub_le _ _)
  rw [show i+2=(i+1)+1 by omega, Nat.succ_mul] at d
  omega

theorem Frames.capture (z : Frames K L f B S x y)
    (l : 0 < L) (hs : s < stride L) (hp : 2*H+2 ≤ p) (hi : i < H) :
    Scan.count S (tag f) (pick p L s i) ≤ profile K s (stride L) i := by
  rw [fibre,Flux.count]
  refine card_le_card_of_injOn x ?_ (z.distinct.mono (filter_subset _ _))
  intro a ha
  obtain ⟨ha',he⟩ := mem_filter.mp ha
  have r := z.clocksOn a ha'
  have d := delay r
  rw [he, pick_val l hs hp hi] at d
  have it := inside l (s+i*stride L)
  have bd := reach hs hp hi
  rw [Nat.succ_mul] at bd
  refine mem_sdiff.mpr ⟨in_ends.mpr ⟨z.triggers a ha',?_⟩,?_⟩
  · intro w hw h
    by_contra! contra
    have := z.isolated a ha' w hw h (by omega)
    omega
  · intro ht
    have := (in_ends.mp ht).2 (y a) (z.responses a ha') r.1
    rw [Nat.succ_mul] at this
    omega

/-- At most three input residues can feed a physical cell. This bound
only prevents a high spike, and says nothing about a guaranteed hit. -/
theorem Frames.peak (z : Frames K L f B S x y)
    (l : 0 < L) (hs : s < stride L) (hp : 2*H+2 ≤ p) (hi : i < H) :
    profile K s (stride L) i ≤ B.card + 3*p := by
  let t := s+i*stride L
  let q := t/L
  let U := S.filter fun a => (tag f a).val ∈ Ico q (q+3)
  have lim : U.card ≤ 3*p := by
    let V : Finset (ℕ × Phase p) := Ico q (q+3) ×ˢ univ
    have ve : V.card = 3*p := by simp [V, Phase, ZMod.card]
    rw [← ve]
    refine card_le_card_of_injOn (fun a : Pair p => ((tag f a).val, a.1)) ?_ ?_
    · intro a ha
      exact mem_product.mpr ⟨(mem_filter.mp ha).2, mem_univ _⟩
    · intro a _ a' _ he
      have u := ZMod.val_injective p (congrArg Prod.fst he)
      have v : a.1 = a'.1 := congrArg Prod.snd he
      apply Prod.ext v
      change f a.1 - a.2 = f a'.1 - a'.2 at u
      rw [v] at u
      exact sub_right_inj.mp u
  let R := K \ (S.image x ∪ S.image y)
  have sub : losses K s (stride L) i ⊆ R ∪ U.image x := by
    intro w hw
    obtain ⟨hw',_,v,hv,g,h⟩ := lost hw
    have bd := reach hs hp hi
    have e : v ≤ w+p*L := by omega
    rw [Nat.succ_mul] at h
    by_cases mem : w ∈ S.image x ∪ S.image y
    · rcases mem_union.mp mem with left|right
      · obtain ⟨a,ha,rfl⟩ := mem_image.mp left
        have eq := z.isolated a ha v hv (by omega) (by omega)
        have d := delay (z.clocksOn a ha)
        refine mem_union_right _ (mem_image.mpr ⟨a,mem_filter.mpr ⟨ha, mem_Ico.mpr ?_⟩,rfl⟩)
        have lo : q*L ≤ t := Nat.div_mul_le_self t L
        have up : t < q*L + L := by
          have r := Nat.mod_add_div' t L
          have l' := Nat.mod_lt t l
          unfold q
          omega
        have sw : stride L ≤ 2*L := Nat.sub_le _ _
        change x a + t < v at g
        have hv' : v ≤ x a+t+stride L := by unfold t;omega
        constructor
        · by_contra! small
          have a1 := Nat.mul_le_mul_right L (Nat.succ_le_of_lt small)
          rw [Nat.succ_mul] at a1
          omega
        · by_contra! large
          have a1 := Nat.mul_le_mul_right L large
          rw [Nat.add_mul] at a1
          omega
      obtain ⟨a,ha,rfl⟩ := mem_image.mp right
      have d := z.clocksOn a ha
      have t1 := d.1
      have t2 := d.2.1
      have := z.isolated a ha v hv (by omega) (by omega)
      omega
    exact mem_union_left _ (mem_sdiff.mpr ⟨hw',mem⟩)
  rw [Flux.count]
  exact (card_le_card sub).trans ((card_union_le _ _).trans
    (Nat.add_le_add z.spare (card_image_le.trans lim)))

end
end Erdos332.Scan

namespace Erdos332.Scan
open Finset Filter
open scoped Classical
open Erdos332.Flux
noncomputable section
set_option autoImplicit false

variable {p : ℕ} [NeZero p] {f : Phase p → Phase p}
  {L s i H m k : ℕ} {S : Finset (Pair p)} {B : Finset (Phase p)}
  {K : Finset ℕ} {x y : Pair p → ℕ}

theorem passes (z : Frames K L f B S x y)
    (hf : regular f B) (l : 0 < L) (hs : s < stride L)
    (wide : m+4 ≤ stride L) (hp : 2*(k+m)+2 ≤ p) (hk : 0 < k)
    (budget : p+2*(contacts B \ S).card + 2*m*(k+m) < (m+1)*B.card) :
    Stage K (stride L) m s k (k+m) B.card := by
  refine ⟨le_rfl, ?_, ?_⟩
  · intro j hj
    have q := z.peak l hs hp hj
    have v := Nat.mul_le_mul_right B.card (show 1+3*(m+1) ≤ stride L+2*m by omega)
    rw [add_mul,one_mul,mul_assoc] at v
    omega
  · exact spread hf S _ (pick_inj l hs hp) _
      (fun _ hi => z.capture l hs hp hi) hk budget

/-- All input conditions are single-tick, schedule, size or internal
phase conditions. There is no assumption on a histogram of delays. -/
def Batch (K : Finset ℕ) (L m k : ℕ) : Prop :=
  ∃ (p : ℕ) (_ : NeZero p) (f : Phase p → Phase p)
    (B : Finset (Phase p)) (S : Finset (Pair p)) (x y : Pair p → ℕ),
    2*(k+m)+2 ≤ p ∧
    p+2*(contacts B \ S).card+2*m*(k+m) < (m+1)*B.card ∧
    regular f B ∧ Frames K L f B S x y

def Scanned (N : ℕ → ℕ) (A : Set ℕ) (L m : ℕ) :=
  0 < L ∧ 0 < m ∧ m+4 ≤ stride L ∧
    ∀ᶠ k in atTop, Batch (marks A (N k)) L m k

variable {N : ℕ → ℕ} {A : Set ℕ}

theorem score (h : Scanned N A L m) : Score.Fixed N A (stride L) m := by
  refine ⟨by have := h.2.2.1; omega, h.2.1, ?_⟩
  filter_upwards [h.2.2.2, eventually_gt_atTop 0] with k v hk
  obtain ⟨p,hp,f,B,S,x,y,a,b,c,d⟩ := v
  intro s hs
  have : NeZero p := hp
  exact Score.from_stage (by have := h.2.2.1; omega)
    (passes d c h.1 hs h.2.2.1 a hk b)

theorem width (h : Scanned N A L m) :
    Law.Width A (m*stride L) := Score.width (score h)

theorem sufficient (h : Scanned N A L m) : HasBoundedGaps (D_A A) :=
  ⟨m*stride L, Nat.mul_pos h.2.1 (score h).1, width h⟩

/-- A square sweep with arbitrary half-size mask and at most one lost
frame per eight prime phases. No restrictions on which frames disappear. -/
def Quadratic (N : ℕ → ℕ) (A : Set ℕ) (L : ℕ) :=
  4 ≤ L ∧ ∀ᶠ k : ℕ in atTop,
  ∃ (p : ℕ) (_ : Fact p.Prime) (B : Finset (Phase p)) (S : Finset (Pair p))
      (x y : Pair p → ℕ),
    16*k+40 ≤ p ∧ p=2*B.card+1 ∧ 8*(contacts B \ S).card ≤ p ∧
    Frames (marks A (N k)) L (fun u => u^2) B S x y

theorem quadratic_scan (h : Quadratic N A L) : Scanned N A L 2 := by
  refine ⟨by have := h.1;omega, by decide, by unfold stride;have := h.1;omega, ?_⟩
  filter_upwards [h.2] with k t
  obtain ⟨p,hp,B,S,x,y,r,w,u,d⟩ := t
  have : Fact p.Prime := hp
  refine ⟨p,inferInstance,fun t => t^2,B,S,x,y,by omega,?_,
    (square_balanced (by omega)).regular_for B, d⟩
  omega

theorem quadratic (h : Quadratic N A L) :
    Score.Fixed N A (stride L) 2 ∧ Law.Width A (2*stride L) ∧ HasBoundedGaps (D_A A) :=
  ⟨score (quadratic_scan h),width (quadratic_scan h),sufficient (quadratic_scan h)⟩

end
end Erdos332.Scan

namespace Erdos332.Scan
open Finset Filter
open scoped Classical
open Erdos332.Flux
noncomputable section
set_option autoImplicit false

variable {p : ℕ} [NeZero p] {f : Phase p → Phase p}
  {L i m k : ℕ} {S : Finset (Pair p)} {B : Finset (Phase p)}
  {K : Finset ℕ} {x y : Pair p → ℕ}
  {N : ℕ → ℕ} {A : Set ℕ}

theorem Frames.capture_aligned (z : Frames K L f B S x y) (hi : i < p) :
    Scan.count S (tag f) (i : Phase p) ≤ profile K 0 L i := by
  rw [fibre,Flux.count]
  refine card_le_card_of_injOn x ?_ (z.distinct.mono (filter_subset _ _))
  intro a ha
  obtain ⟨ha',he⟩ := mem_filter.mp ha
  have r := z.clocksOn a ha'
  have d := delay r
  rw [he, ZMod.val_natCast_of_lt hi] at d
  have bd := Nat.mul_le_mul_right L (Nat.succ_le_of_lt hi)
  rw [Nat.succ_mul] at bd
  refine mem_sdiff.mpr ⟨in_ends.mpr ⟨z.triggers a ha',?_⟩,?_⟩
  · intro w hw h
    by_contra! contra
    have := z.isolated a ha' w hw h (by omega)
    omega
  · intro ht
    have := (in_ends.mp ht).2 (y a) (z.responses a ha') r.1
    rw [Nat.succ_mul] at this
    omega

/-- Only one grid. The cap may be chosen at each prefix. -/
def Aligned (N : ℕ → ℕ) (A : Set ℕ) (L m : ℕ) :=
  0 < L ∧ 0 < m ∧ ∀ᶠ k in atTop, ∃ b,
    Dispersed (clip (profile (marks A (N k)) 0 L) b) (k+m) m k

theorem aligned (h : Scanned N A L m) : Aligned N A L m := by
  refine ⟨h.1,h.2.1,?_⟩
  filter_upwards [h.2.2.2, eventually_gt_atTop 0] with k v hk
  obtain ⟨p,hp,f,B,S,x,y,a,b,c,d⟩ := v
  have : NeZero p := hp
  have inj : Set.InjOn (fun i : ℕ => (i : Phase p)) ↑(range (k+m)) := by
    intro i hi j hj eq
    have := congrArg ZMod.val eq
    have ri := mem_range.mp hi
    have rj := mem_range.mp hj
    change (i : Phase p).val = (j : Phase p).val at this
    rw [ZMod.val_natCast_of_lt (by omega : i < p),
      ZMod.val_natCast_of_lt (by omega : j < p)] at this
    exact this
  exact ⟨B.card, spread c S _ inj _ (fun _ hi => d.capture_aligned (by omega)) hk b⟩

def sharp (L m : ℕ) := (m+1)*L-1

theorem Aligned.positive (h : Aligned N A L m) (t a : ℕ) :
    ∃ x ∈ A, ∃ y ∈ A, t ≤ x ∧ x+a < y ∧ y ≤ x+a+sharp L m := by
  let j := slot L a
  obtain ⟨k,w,b,hk⟩ := ((eventually_ge_atTop (t+j)).and h.2.2).exists
  have sub : Ico j (j+m) ⊆ range (k+m) := by
    intro i hi
    exact mem_range.mpr (by have := (mem_Ico.mp hi).2;omega)
  obtain ⟨i,hi,hu⟩ := hk.large sub (by simp)
  have f := (lt_min_iff.mp hu).2
  obtain ⟨x,hx,y,hy,d,v,u⟩ := pair f
  obtain ⟨l,r⟩ := mem_Ico.mp hi
  have a1 := Nat.mul_le_mul_right L l
  have a2 := Nat.mul_le_mul_right L (show i+1 ≤ j+m from r)
  rw [Nat.add_mul j m L] at a2
  have t1 : a ≤ j*L ∧ j*L+L ≤ a+stride L := inside h.1 a
  refine ⟨x,(mem_marks.mp hx).2,y,(mem_marks.mp hy).2,by omega,by omega,?_⟩
  unfold stride at t1
  unfold sharp
  rw [Nat.succ_mul]
  have := h.1
  omega

theorem Aligned.windows (h : Aligned N A L m) (t : ℕ) (z : ℤ) :
    window A (sharp L m) t z := by
  have a : 0 < m*L := Nat.mul_pos h.2.1 h.1
  have b : 0 < sharp L m := by
    unfold sharp
    rw [Nat.succ_mul]
    have := h.1
    omega
  by_cases u : 0 < z
  · obtain ⟨x,hx,y,hy,xn,l,r⟩ := h.positive t (z-1).toNat
    exact ⟨y,x,hy,hx,by omega,xn,by omega,by omega⟩
  by_cases v : z + ((sharp L m:ℕ):ℤ) ≤ 0
  · obtain ⟨x,hx,y,hy,xn,l,r⟩ := h.positive t (-(z+((sharp L m:ℕ):ℤ))).toNat
    exact ⟨x,y,hx,hy,xn,by omega,by omega,by omega⟩
  obtain ⟨x,hx,_,_,xn,_⟩ := h.positive t 0
  exact ⟨x,x,hx,hx,xn,xn,by omega,by omega⟩

theorem Aligned.width (h : Aligned N A L m) : Law.Width A (sharp L m) := by
  intro z
  by_contra denial
  have small : ∀ d ∈ Set.Ico z (z+((sharp L m:ℕ):ℤ)), (witnesses A d).Finite := by
    intro d hd
    by_contra hn
    exact denial ⟨d,hn,hd.1,hd.2⟩
  obtain ⟨B,hB⟩ := (((Set.finite_Ico z _).biUnion small).image Prod.fst).bddAbove
  obtain ⟨x,y,hx,hy,xn,_,lo,hi⟩ := h.windows (B+1) z
  have : x ≤ B := hB ⟨(x,y),Set.mem_biUnion ⟨lo,hi⟩ ⟨hx,hy,rfl⟩,rfl⟩
  omega

theorem quadratic_sharp (h : Quadratic N A L) :
    Score.Fixed N A (stride L) 2 ∧ Aligned N A L 2 ∧ Law.Width A (3*L-1) := by
  have v := quadratic_scan h
  exact ⟨score v,aligned v,(aligned v).width⟩

end
end Erdos332.Scan

/-! Rotating only the initial phase moves the missing cell at will,
while both input autocorrelations are unchanged. -/
namespace Erdos332.Scan
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false

variable {p : ℕ} [NeZero p]

def squares (p : ℕ) [NeZero p] := (univ : Finset (Phase p)).image fun x => x^2
def mask (p : ℕ) [NeZero p] := univ \ squares p
abbrev sweep (d x : Phase p) := x^2+d

theorem rotate (d : Phase p) (h : Phase p) :
    autocorr univ (sweep d) h = autocorr univ (fun x => x^2) h := by
  simp [autocorr, sweep]

theorem silent (d : Phase p) (a : Pair p) (ha : a ∈ contacts (mask p)) :
    tag (sweep d) a ≠ d := by
  intro eq
  have hh : a.2 ∉ squares p := (mem_sdiff.mp (mem_product.mp ha).2).2
  apply hh
  refine mem_image.mpr ⟨a.1,mem_univ _,?_⟩
  have t := sub_eq_iff_eq_add.mp eq
  change a.1^2+d=d+a.2 at t
  rw [add_comm d] at t
  exact add_right_cancel t

variable [Fact p.Prime]

theorem sweep_balanced (d : Phase p) (hp : 2 < p) : balanced (sweep d) := by
  intro h hh
  simpa only [sweep,add_sub_add_right_eq_sub] using square_balanced hp h hh

theorem mask_size (hp : 2 < p) : p = 2*(mask p).card + 1 := by
  have nz : (2 : ZMod p) ≠ 0 := by
    have := ZMod.val_natCast_of_lt hp
    norm_num at this
    intro ht
    simp [ht] at this
  let g (x : Phase p) := x^2
  let R := squares p
  let n (j : Phase p) := (univ.filter fun x => g x=j).card
  have h0 : (0 : Phase p) ∈ R := mem_image.mpr ⟨0,mem_univ _,by simp⟩
  have z : n 0 = 1 := by
    have ex : (univ.filter fun x => g x=0) = {0} := by ext x; simp [g]
    unfold n
    rw [ex,card_singleton]
  have two : ∀ j ∈ R.erase 0, n j = 2 := by
    intro j hj
    obtain ⟨hn,hj⟩ := mem_erase.mp hj
    obtain ⟨x,_,ex⟩ := mem_image.mp hj
    have hx : x ≠ -x := by
      intro e
      have r : 2*x = 0 := by rw [two_mul]; exact eq_neg_iff_add_eq_zero.mp e
      have r' := (mul_eq_zero.mp r).resolve_left nz
      apply hn
      rw [← ex,r'];simp
    have same : (univ.filter fun y => g y=j) = {x,-x} := by
      ext y
      simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton, g, ← ex]
      exact sq_eq_sq_iff_eq_or_eq_neg
    unfold n
    rw [same,card_pair hx]
  have cs : Fintype.card (Phase p) = p := ZMod.card _
  have s : ∑ j ∈ R, n j = p := by
    unfold n
    rw [sum_card_fiberwise_eq_card_filter, filter_true_of_mem]
    · rw [card_univ,cs]
    · exact fun x h => mem_image.mpr ⟨x,h,rfl⟩
  rw [← add_sum_erase _ _ h0, z, sum_const_nat two, card_erase_of_mem h0] at s
  have size : (mask p).card = p-R.card := by
    unfold mask
    rw [card_sdiff_of_subset (subset_univ _),card_univ,cs]
  have := card_pos.mpr (show R.Nonempty from ⟨0,h0⟩)
  omega

end
end Erdos332.Scan

namespace Erdos332.Scan
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false

variable {p : ℕ} [NeZero p]

def shifted (d : Phase p) := (mask p).image fun t => t-d

theorem same_size (d : Phase p) : (shifted d).card = (mask p).card :=
  card_image_of_injective _ (fun _ _ h => sub_left_inj.mp h)

theorem same_echoes (d t : Phase p) :
    autocorr (shifted d) id t = autocorr (mask p) id t := by
  have inj : Function.Injective (fun w : Phase p => w-d) :=
    fun _ _ h => sub_left_inj.mp h
  simp only [autocorr, shifted, sum_image (inj.injOn), id_eq, sub_sub_sub_cancel_right]

theorem dead (d : Phase p) (a : Pair p) (h : a ∈ contacts (shifted d)) :
    tag (fun u => u^2) a ≠ d := by
  intro e
  obtain ⟨v,hv,eq⟩ := mem_image.mp (mem_product.mp h).2
  have miss := (mem_sdiff.mp hv).2
  have he : a.1^2-a.2=d := e
  have u : a.1^2=v := by
    rw [← eq] at he
    rw [sub_eq_iff_eq_add] at he
    rw [he,add_sub_cancel]
  exact miss (mem_image.mpr ⟨a.1,mem_univ _,u⟩)

end
end Erdos332.Scan

namespace Erdos332.Scan
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false

variable {p : ℕ} [NeZero p] {f : Phase p → Phase p}
  {a b : Pair p} {L J : ℕ} {S : Finset (Pair p)} {B : Finset (Phase p)}
  {K : Finset ℕ} {j : Pair p → ℕ}

def address (a : Pair p) := a.1.val*p + a.2.val

def base (J L : ℕ) (a : Pair p) :=
  J+1+4*(p*L)+address a*(5*(p*L)+1)

def edge (J L p : ℕ) :=
  J+1+4*(p*L)+(p*p)*(5*(p*L)+1)

def first (J L : ℕ) (a : Pair p) := base J L a + a.2.val*L

def last (J L : ℕ) (f : Phase p → Phase p) (j : Pair p → ℕ) (a : Pair p) :=
  first J L a + (tag f a).val*L + j a

def points (J L : ℕ) (f : Phase p → Phase p) (j : Pair p → ℕ) (S : Finset (Pair p)) :=
  S.image (first J L) ∪ S.image (last J L f j)

def jitter (L : ℕ) (j : Pair p → ℕ) := ∀ a, 0 < j a ∧ j a ≤ L

theorem before (a : Pair p) : address a < p*p := by
  have c := Nat.mul_le_mul_right p (Nat.succ_le_of_lt (ZMod.val_lt a.1))
  rw [Nat.succ_mul] at c
  unfold address
  have := ZMod.val_lt a.2
  omega

theorem order (h : a.1.val < b.1.val) : address a < address b := by
  have c := Nat.mul_le_mul_right p (Nat.succ_le_of_lt h)
  rw [Nat.succ_mul] at c
  unfold address
  have := ZMod.val_lt a.2
  omega

theorem addr_inj : Function.Injective (address (p:=p)) := by
  intro a b eq
  have v : a.1.val=b.1.val := by
    rcases lt_trichotomy a.1.val b.1.val with h|h|h
    · exact False.elim ((order h).ne eq)
    · exact h
    · exact False.elim ((order h).ne eq.symm)
  refine Prod.ext (ZMod.val_injective p v) (ZMod.val_injective p ?_)
  unfold address at eq
  rw [v] at eq
  omega

theorem apart (J L : ℕ) (h : address a < address b) :
    first J L a+4*(p*L) < first J L b := by
  have c := Nat.mul_le_mul_right (5*(p*L)+1) (Nat.succ_le_of_lt h)
  rw [Nat.succ_mul] at c
  have := Nat.mul_le_mul_right L (Nat.le_of_lt (ZMod.val_lt a.2))
  unfold first base
  omega

theorem first_inj (J L : ℕ) : Function.Injective (first (p:=p) J L) := by
  intro a b e
  rcases lt_trichotomy (address a) (address b) with h|h|h
  · have := apart J L h;omega
  · exact addr_inj h
  · have := apart J L h;omega

theorem fits_frame (J L : ℕ) (a : Pair p) :
    J+4*(p*L) < first J L a ∧ first J L a+p*L ≤ edge J L p := by
  have c := Nat.mul_le_mul_right (5*(p*L)+1) (Nat.succ_le_of_lt (before a))
  rw [Nat.succ_mul] at c
  have := Nat.mul_le_mul_right L (Nat.le_of_lt (ZMod.val_lt a.2))
  unfold first base edge
  omega

omit [NeZero p] in
theorem stops (j0 : jitter L j) (J : ℕ) (f : Phase p → Phase p)
    (a : Pair p) (hb : (tag f a).val < p) :
    first J L a < last J L f j a ∧ last J L f j a ≤ first J L a+p*L := by
  have c := Nat.mul_le_mul_right L (Nat.succ_le_of_lt hb)
  rw [Nat.succ_mul] at c
  have := j0 a
  unfold last
  omega

theorem clocked (j0 : jitter L j) (J : ℕ) (f : Phase p → Phase p) (a : Pair p) :
    clocks L f a (first J L a) (last J L f j a) := by
  obtain ⟨hl,hu⟩ := stops j0 J f a (ZMod.val_lt _)
  let t := a.2.val + (tag f a).val
  have eq : t = (f a.1).val + (t/p)*p := by
    have e := Nat.mod_add_div' t p
    have u : t % p = (f a.1).val := by
      unfold t
      rw [← ZMod.val_add]
      simp [tag]
    omega
  refine ⟨hl,hu,base J L a,t/p,rfl,?_⟩
  rw [← eq]
  have z := j0 a
  unfold last first t
  rw [Nat.add_mul]
  omega

theorem located (j0 : jitter L j) {z : ℕ} (h : z ∈ points J L f j S) :
    ∃ a ∈ S, (z=first J L a ∨ z=last J L f j a) ∧
      first J L a ≤ z ∧ z ≤ first J L a+p*L := by
  rcases mem_union.mp h with h|h
  · obtain ⟨a,ha,rfl⟩ := mem_image.mp h
    exact ⟨a,ha,.inl rfl,le_rfl,by omega⟩
  obtain ⟨a,ha,rfl⟩ := mem_image.mp h
  have d := stops j0 J f a (ZMod.val_lt _)
  exact ⟨a,ha,.inr rfl,d.1.le,d.2⟩

theorem region (j0 : jitter L j) {z : ℕ} (h : z ∈ points J L f j S) :
    J+4*(p*L)<z ∧ z ≤ edge J L p := by
  obtain ⟨a,_,_,lo,hi⟩ := located j0 h
  have := fits_frame J L a
  omega

theorem created (hp : ∀ t ∈ K, t ≤ J) (size : K.card ≤ B.card)
    (sub : S ⊆ contacts B) (j0 : jitter L j) (f : Phase p → Phase p) :
    Frames (K ∪ points J L f j S) L f B S (first J L) (last J L f j) := by
  refine ⟨sub,?_,?_,fun a _ => clocked j0 J f a, (first_inj J L).injOn, ?_, ?_⟩
  · exact fun a h => mem_union_right _ (mem_union_left _ (mem_image_of_mem _ h))
  · exact fun a h => mem_union_right _ (mem_union_right _ (mem_image_of_mem _ h))
  · intro a _ z hz l u
    rcases mem_union.mp hz with e|e
    · have := hp _ e
      have := (fits_frame J L a).1
      omega
    obtain ⟨b,_,h,w,v⟩ := located j0 e
    rcases lt_trichotomy (address a) (address b) with t|t|t
    · have := apart J L t;omega
    · have eq := addr_inj t
      subst b
      exact h.resolve_left l.ne'
    · have := apart J L t;omega
  · refine (card_le_card ?_).trans size
    intro w hw
    obtain ⟨d,e⟩ := mem_sdiff.mp hw
    exact (mem_union.mp d).resolve_right e

end
end Erdos332.Scan

namespace Erdos332.Scan
open Finset Filter
open scoped Classical
open Erdos332.Flux
noncomputable section
set_option autoImplicit false

structure Plan (L : ℕ) where
  J : ℕ → ℕ
  p : ℕ → ℕ
  prime : ∀ k, Nat.Prime (p k)
  large : ∀ k, 16*k+40 ≤ p k
  long : ∀ k, 2*J k+3 ≤ p k
  ramp : ∀ k, J (k+1) = edge (J k) L (p k)

def bound (k J : ℕ) := 16*k+40+(2*J+3)

def fresh (k J : ℕ) := (Nat.exists_infinite_primes (bound k J)).choose

def times (L : ℕ) : ℕ → ℕ :=
  Nat.rec 0 fun k J => edge J L (fresh k J)

def design (L : ℕ) : Plan L where
  J := times L
  p := fun k => fresh k (times L k)
  prime k := (Nat.exists_infinite_primes (bound k (times L k))).choose_spec.2
  large k := (Nat.le_add_right _ _).trans
    (Nat.exists_infinite_primes (bound k (times L k))).choose_spec.1
  long k := (Nat.le_add_left _ _).trans
    (Nat.exists_infinite_primes (bound k (times L k))).choose_spec.1
  ramp _ := rfl

variable {L : ℕ} (C : Plan L)

instance Plan.primeFact (k : ℕ) : Fact (C.p k).Prime := ⟨C.prime k⟩

theorem Plan.rise : StrictMono C.J := by
  apply strictMono_nat_of_lt_succ
  intro k
  rw [C.ramp]
  unfold edge
  omega

def Plan.schedule (k : ℕ) := C.J (k+1)

structure Readout where
  B : ∀ k, Finset (Phase (C.p k))
  S : ∀ k, Finset (Pair (C.p k))
  j : ∀ k, Pair (C.p k) → ℕ
  half : ∀ k, C.p k = 2*(B k).card+1
  actual : ∀ k, S k ⊆ contacts (B k)
  budget : ∀ k, 8*(contacts (B k) \ S k).card ≤ C.p k
  offset : ∀ k, jitter L (j k)

variable {C}

def Readout.batch (R : Readout C) (k : ℕ) : Finset ℕ :=
  points (C.J k) L (fun u => u^2) (R.j k) (R.S k)

def Readout.sample (R : Readout C) : Set ℕ := {n | ∃ k, n ∈ R.batch k}

theorem Readout.where_is (R : Readout C) {k n : ℕ} (hn : n ∈ R.batch k) :
    C.J k+4*(C.p k*L)<n ∧ n ≤ C.J (k+1) := by
  rw [C.ramp]
  exact region (R.offset k) hn

theorem Readout.prefix (R : Readout C) (k : ℕ) :
    marks R.sample (C.J (k+1)) = marks R.sample (C.J k) ∪ R.batch k := by
  ext n
  rw [mem_marks, mem_union, mem_marks]
  have r : C.J k < C.J (k+1) := C.rise (Nat.lt_succ_self k)
  constructor
  · intro hn
    obtain ⟨t,nt⟩ := hn.2
    have d := R.where_is nt
    rcases lt_trichotomy t k with h|h|h
    · have := C.rise.monotone (show t+1 ≤ k from h)
      exact Or.inl ⟨by omega,hn.2⟩
    · exact Or.inr (h ▸ nt)
    have := C.rise.monotone (show k+1 ≤ t from h)
    omega
  · rintro (⟨a,b⟩|u)
    · exact ⟨by omega,b⟩
    exact ⟨(R.where_is u).2,k,u⟩

theorem Readout.realizes (R : Readout C) (l : 4 ≤ L) :
    Quadratic C.schedule R.sample L := by
  refine ⟨l, Eventually.of_forall fun k => ?_⟩
  have sm : (marks R.sample (C.J k)).card ≤ (R.B k).card := by
    have u : (marks R.sample (C.J k)).card ≤ (Iic (C.J k)).card :=
      card_filter_le _ _
    simp only [Nat.card_Iic] at u
    have := C.long k
    have := R.half k
    omega
  refine ⟨C.p k,inferInstance,R.B k,R.S k,first (C.J k) L,
    last (C.J k) L (fun u => u^2) (R.j k),C.large k,R.half k,R.budget k,?_⟩
  rw [Plan.schedule, R.prefix]
  exact created (fun _ hw => (mem_marks.mp hw).1) sm
    (R.actual k) (R.offset k) (fun u => u^2)

end
end Erdos332.Scan

namespace Erdos332.Scan
open Finset
open scoped Classical
open Erdos332.Flux
noncomputable section
set_option autoImplicit false

variable {L : ℕ} {C : Plan L}

theorem long_prime (C : Plan L) (n : ℕ) : 2 < C.p n := by
  have := C.large n
  omega

def blind (C : Plan L) (r : ℕ) (g : ℕ → ℕ)
    (hg : ∀ i, 0 < g i ∧ g i ≤ L) : Readout C where
  B k := shifted (r : Phase (C.p k))
  S k := contacts (shifted (r : Phase (C.p k)))
  j _ a := g (tag (fun u => u^2) a).val
  half k := by rw [same_size]; exact mask_size (long_prime C k)
  actual _ := Subset.rfl
  budget k := by simp
  offset _ _ := hg _

/-- Sufficiently late close pairs belong to a single frame, even when
the position within a tick and the set of discarded frames vary. -/
theorem one_frame (R : Readout C) {x y k : ℕ} (h : x ∈ R.batch k)
    (v : y ∈ R.sample) (e : x < y) (d : y ≤ x+C.p k*L) :
    ∃ a ∈ R.S k, x=first (C.J k) L a ∧
      y=last (C.J k) L (fun u => u^2) (R.j k) a := by
  obtain ⟨i,hi⟩ := v
  have kx := R.where_is h
  have iy := R.where_is hi
  by_cases same : i=k
  · subst i
    obtain ⟨a,ha,xa,lx,ux⟩ := located (R.offset k) h
    obtain ⟨b,hb,yb,ly,uy⟩ := located (R.offset k) hi
    have eq : a = b := by
      rcases lt_trichotomy (address a) (address b) with s|s|s
      · have := apart (C.J k) L s;omega
      · exact addr_inj s
      · have := apart (C.J k) L s;omega
    subst b
    have ord := (stops (R.offset k) (C.J k) (fun u => u^2) a (ZMod.val_lt _)).1
    refine ⟨a,ha,?_,?_⟩ <;> rcases xa with xa|xa <;> rcases yb with yb|yb <;> omega
  rcases lt_or_gt_of_ne same with u|u
  · have := C.rise.monotone (show i+1 ≤ k from u)
    omega
  have a : C.J (k+1) ≤ C.J i := C.rise.monotone (show k+1 ≤ i from u)
  have b : C.p k*L ≤ C.J (k+1) := by
    rw [C.ramp]
    unfold edge
    omega
  have := C.long i
  have q : C.p k ≤ C.p i := by
    by_cases z : L = 0
    · subst L
      simp only [Nat.mul_zero,add_zero] at d
      omega
    have w : C.p k ≤ C.p k*L := by
      simpa only [Nat.mul_one] using Nat.mul_le_mul_left (C.p k) (show 1 ≤ L by omega)
    omega
  have := Nat.mul_le_mul_right L q
  omega

theorem positive_shape {r : ℕ} {g : ℕ → ℕ} (hg : ∀ i, 0 < g i ∧ g i ≤ L)
    {d : ℕ} (pos : 0 < d)
    (h : (d:ℤ) ∈ D_A (blind C r g hg).sample) :
    ∃ i : ℕ, i ≠ r ∧ d = i*L + g i := by
  let R := blind C r g hg
  obtain ⟨y,x,hy,hx,_,ll,eq⟩ := (mem_iff R.sample (d:ℤ)).mp h (C.J d+1)
  obtain ⟨k,hk⟩ := hx
  have kd : d ≤ k := by
    by_contra! no
    have := (R.where_is hk).2
    have := C.rise.monotone (show k+1 ≤ d from no)
    omega
  have dp : d ≤ C.p k := by have := C.large k;omega
  have dt : d ≤ C.p k * L := by
    have := hg 0
    simpa only [Nat.mul_one] using Nat.mul_le_mul dp (show 1 ≤ L by omega)
  obtain ⟨a,ha,xe,ye⟩ := one_frame R hk hy (by omega) (by omega)
  let t := tag (fun u => u^2) a
  have miss : t ≠ (r : Phase (C.p k)) := dead _ a ha
  have nt : t.val ≠ r := by
    intro e
    apply miss
    rw [← e,ZMod.natCast_zmod_val]
  refine ⟨t.val,nt,?_⟩
  have gap : y = x+t.val*L+g t.val := by rw [xe,ye];rfl
  omega

theorem missing_cell (C : Plan L) (r : ℕ) (g : ℕ → ℕ)
    (hg : ∀ i, 0 < g i ∧ g i ≤ L) {d : ℕ}
    (l : r*L < d) (u : d ≤ (r+1)*L) :
    (d:ℤ) ∉ D_A (blind C r g hg).sample := by
  intro h
  obtain ⟨i,hi,e⟩ := positive_shape hg (by omega) h
  have q := hg i
  rcases lt_or_gt_of_ne hi with a|a
  · have := Nat.mul_le_mul_right L (Nat.succ_le_of_lt a)
    rw [Nat.succ_mul] at this
    omega
  have : (r+1)*L ≤ i*L := Nat.mul_le_mul_right L (Nat.succ_le_of_lt a)
  omega

theorem optimal (L : ℕ) (l : 4 ≤ L) :
    ∃ A : Set ℕ, Quadratic (design L).schedule A L ∧
      Score.Fixed (design L).schedule A (stride L) 2 ∧
      Law.Width A (3*L-1) ∧ ∀ w < 3*L-1, ¬ Law.Width A w := by
  let g (i : ℕ) := if i=0 then 1 else L
  have hg (i : ℕ) : 0 < g i ∧ g i ≤ L := by unfold g;split <;> omega
  let R := blind (design L) 1 g hg
  have r := R.realizes l
  obtain ⟨a,_,b⟩ := quadratic_sharp r
  refine ⟨R.sample,r,a,b,?_⟩
  intro w hw test
  obtain ⟨d,hd,lo,hi⟩ := test 2
  have hd' : (d.toNat:ℤ) ∈ D_A R.sample := by rwa [Int.toNat_of_nonneg (by omega)]
  obtain ⟨i,ne,e⟩ := positive_shape hg (by omega) hd'
  by_cases z : i=0
  · simp [z,g] at e
    omega
  have h := Nat.mul_le_mul_right L (show 2 ≤ i by omega)
  rw [show g i=L by simp [z,g]] at e
  omega

end
end Erdos332.Scan

namespace Erdos332.Scan
open Finset Filter
open scoped Classical
open Erdos332.Flux
noncomputable section
set_option autoImplicit false

theorem meets {N : ℕ → ℕ} {A : Set ℕ} {L m : ℕ}
    (h : Scanned N A L m) : erdos_332.answer A := by
  have v := score h
  refine ⟨stride L,m,v.1,v.2.1,fun s hs j => ?_⟩
  obtain ⟨k,d,t⟩ := ((eventually_ge_atTop ((stride L+2*m)*j)).and v.2.2).exists
  exact ⟨N k,k+m,Score.to_stage v.1 le_rfl d (t s hs)⟩

/-- The schedule is chosen before the masks, retained contacts, jitter,
or the target cell. All experiments use the same test and width. -/
theorem application (L : ℕ) (l : 4 ≤ L) :
    ∃ C : Plan L,
      (∀ R : Readout C,
        erdos_332.answer R.sample ∧
        Score.Fixed C.schedule R.sample (2*L-1) 2 ∧
        Law.Width R.sample (3*L-1)) ∧
      (∀ r : ℕ, ∃ R : Readout C, ∀ d : ℕ, r*L < d →
        d ≤ (r+1)*L → (d:ℤ) ∉ D_A R.sample) ∧
      (∃ A : Set ℕ, Quadratic C.schedule A L ∧ Law.Width A (3*L-1) ∧
        ∀ w < 3*L-1, ¬ Law.Width A w) := by
  refine ⟨design L,?_,?_,?_⟩
  · intro R
    have q := R.realizes l
    exact ⟨meets (quadratic_scan q), (quadratic_sharp q).1, (quadratic_sharp q).2.2⟩
  · intro r
    have hg : ∀ _i : ℕ, 0 < (1:ℕ) ∧ 1 ≤ L := fun _ => ⟨Nat.zero_lt_one,by omega⟩
    exact ⟨blind _ r (fun _ => 1) hg, fun _ => missing_cell _ r _ hg⟩
  obtain ⟨A,h,_,w,t⟩ := optimal L l
  exact ⟨A,h,w,t⟩

end
end Erdos332.Scan

/-! A shorter sufficient condition with neither isolated frames nor an
exhaustive account of a prefix. It only uses the two separate input
autocorrelations and a total sample size. -/
namespace Erdos332.Scan
open Finset Filter
open scoped Classical
noncomputable section
set_option autoImplicit false

variable {p : ℕ} [NeZero p] {f : Phase p → Phase p} {B : Finset (Phase p)}
    {S : Finset (Pair p)} {m L j : ℕ} {A : Set ℕ}

theorem enough (sub : S ⊆ contacts B)
    (margin : (p-m)*mixed f B < S.card^2) :
    p-m < (S.image (tag f)).card := by
  let V := S.image (tag f)
  let z := count S (tag f)
  have totalV : ∑ r ∈ V, z r = S.card := by
    have same : ∑ r ∈ V, z r = ∑ r, z r := by
      refine sum_subset (subset_univ V) ?_
      intro r _ h
      rw [show z r = _ from fibre S (tag f) r]
      apply card_eq_zero.mpr
      refine eq_empty_iff_forall_notMem.mpr ?_
      intro a ha
      obtain ⟨x,y⟩ := mem_filter.mp ha
      exact h (mem_image.mpr ⟨a,x,y⟩)
    rw [same]
    exact count_total _ _
  have small : (∑ r ∈ V, (z r)^2) ≤ mixed f B := by
    rw [← internal]
    refine le_trans (sum_le_sum (g:=fun r => (count (contacts B) (tag f) r)^2)
      (fun r _ => Nat.pow_le_pow_left ?_ 2)) ?_
    · exact sum_le_sum_of_subset_of_nonneg sub fun _ _ _ => Nat.zero_le _
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => Nat.zero_le _
  have cs : (∑ i ∈ V, z i)^2 ≤ V.card * ∑ i ∈ V, (z i)^2 := by
    simpa using sum_mul_sq_le_sq_mul_sq V (fun _ => (1:ℕ)) z
  rw [totalV] at cs
  by_contra! h
  exact (not_lt_of_ge (cs.trans (Nat.mul_le_mul h small))) margin

theorem hits (sub : S ⊆ contacts B) (margin : (p-m)*mixed f B < S.card^2)
    (jok : j+m ≤ p) :
    ∃ a ∈ S, j ≤ (tag f a).val ∧ (tag f a).val < j+m := by
  have large := enough sub margin
  let R := (S.image (tag f)).image ZMod.val
  have nr : R.card = (S.image (tag f)).card :=
    card_image_of_injective _ (ZMod.val_injective p)
  by_contra! h
  have sub' : R ⊆ range p \ Ico j (j+m) := by
    intro n hn
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hn
    obtain ⟨a,hx,rfl⟩ := mem_image.mp ht
    exact mem_sdiff.mpr ⟨mem_range.mpr (ZMod.val_lt _), fun hi =>
      (not_lt_of_ge (h a hx (mem_Ico.mp hi).1)) (mem_Ico.mp hi).2⟩
  have d := card_le_card sub'
  have l : Ico j (j+m) ⊆ range p := by
    intro i hi
    exact mem_range.mpr (lt_of_lt_of_le (mem_Ico.mp hi).2 jok)
  rw [nr, card_sdiff_of_subset l, card_range, Nat.card_Ico] at d
  omega

/-- Only late triggers and responses. Distinct indices may use the same
integer point. There can be arbitrarily many other points of A. -/
def Signal (A : Set ℕ) (L m : ℕ) :=
  0 < L ∧ 0 < m ∧ ∀ n : ℕ,
    ∃ (p : ℕ) (_ : NeZero p) (f : Phase p → Phase p)
      (B : Finset (Phase p)) (S : Finset (Pair p)),
       n ≤ p ∧ S ⊆ contacts B ∧ (p-m)*mixed f B < S.card^2 ∧
       ∀ a ∈ S, ∃ x ∈ A, ∃ y ∈ A, n ≤ x ∧ clocks L f a x y

theorem Signal.positive (h : Signal A L m) (t a : ℕ) :
    ∃ x ∈ A, ∃ y ∈ A, t ≤ x ∧ x+a < y ∧ y ≤ x+a+sharp L m := by
  let j := slot L a
  obtain ⟨p,hp,f,B,S,d,s,e,r⟩ := h.2.2 (t+j+m)
  have : NeZero p := hp
  obtain ⟨z,hz,w,u⟩ := hits s e (j:=j) (by omega)
  obtain ⟨x,hx,y,hy,xl,c⟩ := r z hz
  have q := delay c
  have v := Nat.mul_le_mul_right L w
  have l := Nat.mul_le_mul_right L (Nat.succ_le_of_lt u)
  rw [Nat.succ_mul,Nat.add_mul] at l
  have t1 : a ≤ j*L ∧ j*L+L ≤ a+stride L := inside h.1 a
  unfold stride at t1
  refine ⟨x,hx,y,hy,by omega,by omega,?_⟩
  unfold sharp
  rw [Nat.succ_mul]
  have := h.1
  omega

theorem Signal.windows (h : Signal A L m) (t : ℕ) (z : ℤ) :
    window A (sharp L m) t z := by
  have a : 0 < m*L := Nat.mul_pos h.2.1 h.1
  have b : 0 < sharp L m := by
    unfold sharp
    rw [Nat.succ_mul]
    have := h.1
    omega
  by_cases u : 0 < z
  · obtain ⟨x,hx,y,hy,xn,l,r⟩ := h.positive t (z-1).toNat
    exact ⟨y,x,hy,hx,by omega,xn,by omega,by omega⟩
  by_cases v : z + ((sharp L m:ℕ):ℤ) ≤ 0
  · obtain ⟨x,hx,y,hy,xn,l,r⟩ := h.positive t (-(z+((sharp L m:ℕ):ℤ))).toNat
    exact ⟨x,y,hx,hy,xn,by omega,by omega,by omega⟩
  obtain ⟨x,hx,_,_,xn,_⟩ := h.positive t 0
  exact ⟨x,x,hx,hx,xn,xn,by omega,by omega⟩

theorem Signal.width (h : Signal A L m) : Flux.Law.Width A (sharp L m) := by
  intro z
  by_contra denial
  have small : ∀ d ∈ Set.Ico z (z+((sharp L m:ℕ):ℤ)), (witnesses A d).Finite := by
    intro d hd
    by_contra hn
    exact denial ⟨d,hn,hd.1,hd.2⟩
  obtain ⟨B,hB⟩ := (((Set.finite_Ico z _).biUnion small).image Prod.fst).bddAbove
  obtain ⟨x,y,hx,hy,xn,_,lo,hi⟩ := h.windows (B+1) z
  have : x ≤ B := hB ⟨(x,y),Set.mem_biUnion ⟨lo,hi⟩ ⟨hx,hy,rfl⟩,rfl⟩
  omega


/-- The scan budget implies the strict signal margin even after
discarding any triggers before an arbitrary fixed threshold. -/
theorem by_margin {p m b e u M : ℕ} (hm : m ≤ p) (hb : b ≤ p)
    (ht : u + e = p*b) (reg : M + b^2 ≤ p*b^2 + p*b)
    (gap : p + 2*e < (m+1)*b) : (p-m)*M < u^2 := by
  have hp : 0 < p := by
    by_contra! h
    rw [show b = 0 by omega, mul_zero] at gap
    omega
  have hpos : 0 < b := by
    by_contra! h
    rw [show b = 0 by omega, mul_zero] at gap
    omega
  obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le hm
  subst p
  rw [Nat.add_sub_cancel_left]
  have h1 := Nat.mul_le_mul_left r reg
  have h2 := Nat.mul_lt_mul_of_pos_left gap (Nat.mul_pos hp hpos)
  have h3 := Nat.mul_le_mul_left (m*b) hb
  have h4 := congrArg (fun t : ℕ => t^2) ht
  have h5 := congrArg (fun t : ℕ => 2*t*e) ht
  nlinarith only [h1,h2,h3,h4,h5,Nat.zero_le (e^2)]

open Erdos332.Flux

theorem Scanned.toSignal {N : ℕ → ℕ} (scan : Scanned N A L m) :
    Signal A L m := by
  refine ⟨scan.1,scan.2.1,?_⟩
  intro n
  obtain ⟨k,v,hn⟩ := (scan.2.2.2.and (eventually_ge_atTop n)).exists
  obtain ⟨p,hp,f,B,S,x,y,hk,band,reg,fm⟩ := v
  have : NeZero p := hp
  let R := S.filter (fun a => n ≤ x a)
  have sr : R ⊆ S := filter_subset _ _
  have small : (S \ R).card ≤ n := by
    have h : (S \ R).image x ⊆ range n := by
      intro i hi
      obtain ⟨a,hs,rfl⟩ := mem_image.mp hi
      obtain ⟨ha,hb⟩ := mem_sdiff.mp hs
      exact mem_range.mpr (lt_of_not_ge (fun hx => hb (mem_filter.mpr ⟨ha,hx⟩)))
    have e := card_le_card h
    have subR : (↑(S \ R) : Set (Pair p)) ⊆ ↑S := by
      intro a ha
      exact (Finset.mem_sdiff.mp ha).1
    rw [card_range, card_image_of_injOn (fm.distinct.mono subR)] at e
    exact e
  have sb : S.card ≤ p*B.card := by simpa only [total] using card_le_card fm.subset
  have hb : B.card ≤ p := by
    have b := card_le_univ B
    rwa [show Fintype.card (Phase p) = p from ZMod.card _] at b
  rw [card_sdiff_of_subset fm.subset,total] at band
  rw [card_sdiff_of_subset sr] at small
  have size := card_le_card sr
  have slack : n ≤ m*(k+m) :=
    hn.trans (le_trans (Nat.le_add_right k m) (Nat.le_mul_of_pos_left _ scan.2.1))
  rw [mul_assoc 2 m] at band
  refine ⟨p,hp,f,B,R,by omega,sr.trans fm.subset,?_,?_⟩
  · exact by_margin (e:=p*B.card-R.card) (by omega) hb (by omega) reg (by omega)
  intro a ha
  obtain ⟨r,s⟩ := mem_filter.mp ha
  exact ⟨x a,(mem_marks.mp (fm.triggers a r)).2,y a,(mem_marks.mp (fm.responses a r)).2,
    s,fm.clocksOn a r⟩

end
end Erdos332.Scan

/-! A one-number criterion on an arbitrary subset of the naturals.
Only occupancy of single sites or single intervals needs to be read. -/
namespace Erdos332.Scan
open Finset Filter
open scoped Classical
noncomputable section
set_option autoImplicit false

variable {p : ℕ} [NeZero p] {f : Phase p → Phase p} {B : Finset (Phase p)}
    {m L J : ℕ} {A : Set ℕ}

def absent (A : Set ℕ) (J L : ℕ) (B : Finset (Phase p)) :=
  (contacts B).filter (fun a => first J L a ∉ A)

def unanswered (A : Set ℕ) (J L : ℕ) (f : Phase p → Phase p) (B : Finset (Phase p)) :=
  (contacts B).filter (fun a => ¬ ∃ y ∈ A, clocks L f a (first J L a) y)

def blanks (A : Set ℕ) (J L : ℕ) (f : Phase p → Phase p) (B : Finset (Phase p)) :=
  (absent A J L B).card + (unanswered A J L f B).card

/-- Each row and column of the template has fixed positions.
The two vacancy totals are read separately. No joint tests on A. -/
def Tally (A : Set ℕ) (L m : ℕ) :=
  0 < L ∧ 0 < m ∧ ∀ n : ℕ, ∃ (J p : ℕ) (_ : NeZero p)
    (f : Phase p → Phase p) (B : Finset (Phase p)),
    n ≤ J ∧ n ≤ p ∧ (p-m)*mixed f B < (p*B.card-blanks A J L f B)^2

theorem Tally.toSignal (h : Tally A L m) : Signal A L m := by
  refine ⟨h.1,h.2.1,?_⟩
  intro n
  obtain ⟨J,p,hp,f,B,a,b,w⟩ := h.2.2 n
  have : NeZero p := hp
  let U := absent A J L B
  let V := unanswered A J L f B
  let S := contacts B \ (U ∪ V)
  have size : p*B.card-blanks A J L f B ≤ S.card := by
    have d := card_union_le U V
    have g := card_le_card (inter_subset_right (s₁:=contacts B) (s₂:=U ∪ V))
    have z := card_sdiff_add_card_inter (contacts B) (U ∪ V)
    rw [total] at z
    change p*B.card-(U.card+V.card) ≤ (contacts B \ (U ∪ V)).card
    omega
  refine ⟨p,hp,f,B,S,b,sdiff_subset,
    lt_of_lt_of_le w (Nat.pow_le_pow_left size 2),?_⟩
  intro a' ha
  obtain ⟨hs,hu⟩ := Finset.mem_sdiff.mp ha
  have hx : first J L a' ∈ A := by
    by_contra x
    exact hu (mem_union_left _ (mem_filter.mpr ⟨hs,x⟩))
  have hy : ∃ y ∈ A, clocks L f a' (first J L a') y := by
    by_contra x
    exact hu (mem_union_right _ (mem_filter.mpr ⟨hs,x⟩))
  obtain ⟨y,hY,cl⟩ := hy
  exact ⟨_,hx,_,hY,by have := (fits_frame J L a').1; omega,cl⟩

theorem Tally.width (h : Tally A L m) : Flux.Law.Width A (sharp L m) :=
  h.toSignal.width

theorem Tally.sufficient (h : Tally A L m) : HasBoundedGaps (D_A A) := by
  refine ⟨sharp L m,?_,h.width⟩
  have := Nat.mul_pos h.2.1 h.1
  unfold sharp
  rw [Nat.succ_mul]
  have := h.1
  omega

/-- For the fixed quadratic template, take the best half of the columns.
The sum of their vacancy counts is a single statistic of A. -/
def Columns (C : Plan L) (A : Set ℕ) :=
  ∀ n : ℕ, ∃ k ≥ n, ∃ B : Finset (Phase (C.p k)), C.p k=2*B.card+1 ∧
    8*blanks A (C.J k) L (fun u => u^2) B ≤ C.p k

variable {C : Plan L}

theorem Columns.tally (h : Columns C A) (l : 0 < L) :
    Tally A L 2 := by
  refine ⟨l,by decide,?_⟩
  intro n
  obtain ⟨k,hk,B,b,nb⟩ := h n
  have t := C.large k
  have u : k ≤ C.J k := C.rise.id_le k
  let e := blanks A (C.J k) L (fun z => z^2) B
  have g : e ≤ C.p k*B.card :=
    le_trans (by change 8*e ≤ C.p k at nb;omega : e ≤ C.p k)
      (Nat.le_mul_of_pos_right _ (by omega))
  have hb : B.card ≤ C.p k := by omega
  change 8*e ≤ C.p k at nb
  refine ⟨C.J k,C.p k,inferInstance,fun z => z^2,B,hk.trans u,by omega,?_⟩
  exact by_margin (e:=e) (by omega) hb (Nat.sub_add_cancel g)
    ((square_balanced (by omega)).regular_for B) (by omega)

theorem Columns.width (h : Columns C A) (l : 0 < L) :
    Flux.Law.Width A (3*L-1) := (h.tally l).width

theorem full_columns (C : Plan L) (r : ℕ) (g : ℕ → ℕ)
    (hg : ∀ i, 0 < g i ∧ g i ≤ L) :
    Columns C (blind C r g hg).sample := by
  let R := blind C r g hg
  intro n
  refine ⟨n,le_rfl,R.B n,R.half n,?_⟩
  have a : absent R.sample (C.J n) L (R.B n) = ∅ := by
    refine eq_empty_iff_forall_notMem.mpr ?_
    intro z hz
    obtain ⟨hx,hy⟩ := mem_filter.mp hz
    exact hy ⟨n,mem_union_left _ (mem_image.mpr ⟨z,hx,rfl⟩)⟩
  have b : unanswered R.sample (C.J n) L (fun u => u^2) (R.B n) = ∅ := by
    refine eq_empty_iff_forall_notMem.mpr ?_
    intro z hz
    obtain ⟨hx,hy⟩ := mem_filter.mp hz
    exact hy ⟨last (C.J n) L (fun u => u^2) (R.j n) z,
      ⟨n,mem_union_right _ (mem_image.mpr ⟨z,hx,rfl⟩)⟩,
      clocked (R.offset n) _ _ _⟩
  change 8*blanks R.sample _ _ _ _ ≤ _
  simp [blanks,a,b]

theorem column_law (C : Plan L) (l : 0 < L) :
    (∀ A : Set ℕ, Columns C A → Flux.Law.Width A (3*L-1)) ∧
    (∀ r : ℕ, ∃ A : Set ℕ, Columns C A ∧ ∀ d : ℕ, r*L < d →
      d ≤ (r+1)*L → (d:ℤ) ∉ D_A A) ∧
    (∃ A : Set ℕ, Columns C A ∧ ∀ w < 3*L-1, ¬ Flux.Law.Width A w) := by
  refine ⟨fun _ h => h.width l,?_,?_⟩
  · intro r
    have hg : ∀ _i : ℕ, 0 < (1:ℕ) ∧ 1 ≤ L := fun _ => ⟨Nat.zero_lt_one,l⟩
    exact ⟨_,full_columns C r _ hg,fun _ => missing_cell C r _ hg⟩
  let g (i : ℕ) := if i=0 then 1 else L
  have hg (i : ℕ) : 0 < g i ∧ g i ≤ L := by unfold g;split <;> omega
  refine ⟨_,full_columns C 1 g hg,?_⟩
  intro w hw test
  obtain ⟨d,hd,lo,hi⟩ := test 2
  have hd' : (d.toNat:ℤ) ∈ D_A (blind C 1 g hg).sample := by
    rwa [Int.toNat_of_nonneg (by omega)]
  obtain ⟨i,ne,e⟩ := positive_shape hg (by omega) hd'
  by_cases z : i=0
  · simp [z,g] at e
    omega
  have h := Nat.mul_le_mul_right L (show 2 ≤ i by omega)
  rw [show g i=L by simp [z,g]] at e
  omega

end
end Erdos332.Scan

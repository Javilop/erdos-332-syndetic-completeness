import Flux

/-! Lowering the clipping level can only improve the effective support
ratio. Everything is expressed with products of natural numbers. -/
namespace Erdos332.Flux.Score
open Finset Filter
open scoped Classical
noncomputable section
set_option autoImplicit false

theorem flatten {a b H : ℕ} (x : ℕ → ℕ) (h : a ≤ b) :
    energy (clip x a) H * (mass (clip x b) H)^2 ≤
      energy (clip x b) H * (mass (clip x a) H)^2 := by
  let u := clip x a
  let v := clip x b
  let D := ∑ i ∈ range H, u i * v i
  have e : energy u H + a * mass v H = D + a * mass u H := by
    unfold energy D mass
    rw [mul_sum,mul_sum,← sum_add_distrib,← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    change (min a (x i))^2 + a * min b (x i) =
      min a (x i) * min b (x i) + a * min a (x i)
    rcases le_total a (x i) with s|s
    · rw [min_eq_left s];ring
    · rw [min_eq_right s,min_eq_right (s.trans h)];ring
  have ub : energy u H ≤ a * mass u H := by
    unfold energy mass
    rw [mul_sum]
    exact sum_le_sum fun i _ => by
      rw [pow_two]
      exact Nat.mul_le_mul_right _ (min_le_left _ _)
  have st : mass u H ≤ mass v H :=
    sum_le_sum fun i _ => min_le_min_right _ h
  have d : energy u H * mass v H ≤ D * mass u H := by
    nlinarith [Nat.mul_le_mul_right (mass u H) (le_of_eq e),
      Nat.mul_le_mul_right (mass u H) (le_of_eq e.symm),
      Nat.mul_le_mul ub st]
  change energy u H * (mass v H)^2 ≤ energy v H * (mass u H)^2
  rcases Nat.eq_zero_or_pos (energy u H) with z|p
  · simp [z]
  apply Nat.le_of_mul_le_mul_left _ p
  calc
    _ = (energy u H * mass v H)^2 := by ring
    _ ≤ (D * mass u H)^2 := Nat.pow_le_pow_left d _
    _ ≤ energy u H * energy v H * (mass u H)^2 := by
      rw [mul_pow]
      exact Nat.mul_le_mul_right _ (sum_mul_sq_le_sq_mul_sq (range H) u v)
    _ = _ := by ring

end
end Erdos332.Flux.Score

/-! No external choice of cap. -/
namespace Erdos332.Flux.Score
open Finset Filter
open scoped Classical
noncomputable section
set_option autoImplicit false

def cap (x : ℕ → ℕ) (H C : ℕ) := ((range H).sup x + C - 1) / C

variable {x : ℕ → ℕ} {C H b m k : ℕ}

theorem cap_le (p : 0 < C) :
    cap x H C ≤ b ↔ ∀ i < H, x i ≤ C*b := by
  unfold cap
  rw [Nat.div_le_iff_le_mul p,mul_comm b]
  constructor
  · intro l i h
    have d : x i ≤ (range H).sup x := le_sup (mem_range.mpr h)
    omega
  · intro h
    have d : (range H).sup x ≤ C*b := Finset.sup_le fun i r => h i (mem_range.mp r)
    omega

theorem clip_bound (x : ℕ → ℕ) (H b : ℕ) (p : 0 < C) :
    mass (clip x b) H ≤ C * mass (clip x (cap x H C)) H := by
  unfold mass
  rw [mul_sum]
  apply sum_le_sum
  intro i t
  apply (min_le_right b (x i)).trans
  unfold clip
  rcases le_total (cap x H C) (x i) with h|h
  · rw [min_eq_left h]
    exact (cap_le p).mp le_rfl i (mem_range.mp t)
  rw [min_eq_right h]
  exact Nat.le_mul_of_pos_left _ p

def Good (x : ℕ → ℕ) (C H m k : ℕ) : Prop :=
  let f := clip x (cap x H C)
  C*(H-m)*energy f H + 2*k*m*mass f H < C*(mass f H)^2

theorem condense {u v d e r j : ℕ}
    (p : 0 < C) (a : v ≤ C*u) (h : d*v^2 ≤ e*u^2) (z : r*e+j*v < v^2) :
    C*r*d+j*u < C*u^2 := by
  have up : 0 < u := by
    by_contra! no
    have t : u = 0 := by omega
    simp [t] at a
    simp [a] at z
  apply Nat.lt_of_mul_lt_mul_right (a:=v^2)
  calc
    _ = C*r*(d*v^2) + (j*u*v)*v := by ring
    _ ≤ C*r*(e*u^2) + (j*u*v)*(C*u) :=
      Nat.add_le_add (Nat.mul_le_mul_left _ h) (Nat.mul_le_mul_left _ a)
    _ = C*u^2*(r*e+j*v) := by ring
    _ < C*u^2*v^2 := Nat.mul_lt_mul_of_pos_left z (by positivity)

theorem good (p : 0 < C) (t : ∀ i < H, x i ≤ C*b)
    (s : Dispersed (clip x b) H m k) : Good x C H m k :=
  condense p (clip_bound x H b p) (flatten x ((cap_le p).mpr t)) s

end
end Erdos332.Flux.Score

/-! A single inequality at each phase suffices. -/
namespace Erdos332.Flux.Score
open Finset Filter
open scoped Classical
noncomputable section
set_option autoImplicit false

variable {H k j L m s b : ℕ} {S : Finset ℕ} {A : Set ℕ} {N : ℕ → ℕ}

theorem from_stage (p : 0 < L) (t : Stage S L m s k H b) :
    Good (profile S s L) (L+2*m) H m k :=
  good (by omega) t.2.1 t.2.2

theorem to_stage (p : 0 < L) (h : k+m ≤ H) (r : (L+2*m)*j ≤ k)
    (t : Good (profile S s L) (L+2*m) H m k) :
    ∃ b, Stage S L m s j H b := by
  let C := L+2*m
  let x := profile S s L
  let a := cap x H C
  let f := clip x a
  have pos : 0 < C := by unfold C;omega
  have w : j ≤ C*j := Nat.le_mul_of_pos_left j pos
  refine ⟨a, Nat.add_le_add_right (w.trans r) m |>.trans h,
      (cap_le pos).mp le_rfl,?_⟩
  apply Nat.lt_of_mul_lt_mul_left (a:=C)
  change C*((H-m)*energy f H + 2*j*m*mass f H) < C*(mass f H)^2
  calc
    _ = C*(H-m)*energy f H + 2*(C*j)*m*mass f H := by ring
    _ ≤ C*(H-m)*energy f H + 2*k*m*mass f H :=
      Nat.add_le_add_left (Nat.mul_le_mul_right _
        (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 r))) _
    _ < C*(mass f H)^2 := t

def Free (A : Set ℕ) (L m : ℕ) :=
  0 < L ∧ 0 < m ∧ ∀ s < L, ∀ k : ℕ, ∃ n H : ℕ, k+m ≤ H ∧
    Good (profile (marks A n) s L) (L+2*m) H m k

def Fixed (N : ℕ → ℕ) (A : Set ℕ) (L m : ℕ) :=
  0 < L ∧ 0 < m ∧ ∀ᶠ k in atTop, ∀ s < L,
    Good (profile (marks A (N k)) s L) (L+2*m) (k+m) m k

theorem equivalent : Free A L m ↔ Test A L m := by
  constructor
  · intro h
    refine ⟨h.1,h.2.1,fun s l j => ?_⟩
    obtain ⟨n,H,r,t⟩ := h.2.2 s l ((L+2*m)*j)
    exact ⟨n,H,to_stage h.1 r le_rfl t⟩
  intro h
  refine ⟨h.1,h.2.1,fun s l k => ?_⟩
  obtain ⟨n,H,b,t⟩ := h.2.2 s l k
  exact ⟨n,H,t.1,from_stage h.1 t⟩

theorem of_schedule {b : ℕ → ℕ} (a : Law.Scheduled N b A L m) :
    Fixed N A L m := by
  refine ⟨a.1,a.2.1,?_⟩
  filter_upwards [a.2.2] with k t
  exact fun s l => from_stage a.1 (t s l)

theorem width (r : Fixed N A L m) : Law.Width A (m*L) := by
  have h : Test A L m := by
    refine ⟨r.1,r.2.1,fun s l j => ?_⟩
    obtain ⟨k,d,t⟩ := ((eventually_ge_atTop ((L+2*m)*j)).and r.2.2).exists
    exact ⟨N k,k+m,to_stage r.1 le_rfl d (t s l)⟩
  exact h.width

end
end Erdos332.Flux.Score

namespace Erdos332.Flux.Score
open Finset Filter
open scoped Classical
noncomputable section
set_option autoImplicit false
open Set Law

def Proposed (N : ℕ → ℕ) (A : Set ℕ) := ∃ L m, Fixed N A L m

theorem sufficient (N : ℕ → ℕ) (A : Set ℕ) :
    Proposed N A → HasBoundedGaps (D_A A) := by
  rintro ⟨L,m,t⟩
  exact ⟨m*L,Nat.mul_pos t.2.1 t.1,width t⟩

def cell (N : ℕ → ℕ) (u : ℕ × ℕ × ℕ) :=
  {w : ℕ → Bool | 0 < u.1 ∧ 0 < u.2.1 ∧ ∀ k ≥ u.2.2, ∀ s < u.1,
    Good (profile (marks (tape w) (N k)) s u.1) (u.1+2*u.2.1) (k+u.2.1) u.2.1 k}

theorem cell_closed (N : ℕ → ℕ) (u : ℕ × ℕ × ℕ) :
    IsClosed (cell N u) := by
  by_cases a : 0 < u.1
  · by_cases c : 0 < u.2.1
    · simp only [cell,a,c,true_and,ofPred_forall]
      exact isClosed_iInter fun k => isClosed_iInter fun _ =>
        isClosed_iInter fun s => isClosed_iInter fun _ =>
        finite_closed (N k) (fun S => Good (profile S s u.1) (u.1+2*u.2.1) (k+u.2.1) u.2.1 k)
    simp [cell,c]
  simp [cell,a]

theorem f_sigma (N : ℕ → ℕ) :
    ∃ C : ℕ × ℕ × ℕ → Set (ℕ → Bool), (∀ u, IsClosed (C u)) ∧
      {w | Proposed N (tape w)} = ⋃ u, C u := by
  refine ⟨cell N,cell_closed N,?_⟩
  ext w
  simp only [Proposed,Fixed,mem_ofPred_eq,mem_iUnion,cell,eventually_atTop]
  constructor
  · rintro ⟨L,m,a,c,k,y⟩
    exact ⟨(L,m,k),a,c,y⟩
  rintro ⟨⟨L,m,k⟩,a,c,y⟩
  exact ⟨L,m,a,c,k,y⟩

theorem subword (N : ℕ → ℕ) (X : Set ℕ) :
    ∃ Y ⊆ X, D_A Y = D_A X ∧ ¬ Proposed N Y := by
  let T (i : ℕ) := (∑ k ∈ Finset.range ((2*i+2)^2+1), N k)+1
  obtain ⟨Y,y,s,f,w,h⟩ := batch_cover X T
  refine ⟨Y,y,s,?_⟩
  rintro ⟨L,m,p,_,e⟩
  let c := L+2*m
  obtain ⟨a,u⟩ := eventually_atTop.mp e
  let k := a+c
  have r : a ≤ c*k := by
    have l : a ≤ k := Nat.le_add_right _ _
    exact l.trans (Nat.le_mul_of_pos_left _ (by unfold c;omega))
  obtain ⟨_,v'⟩ := to_stage p (le_refl _) (le_refl (c*k)) (u _ r 0 p)
  have v := over_stage v'
  have st : marks Y (N (c*k)) ⊆ (Finset.range (k/2)).biUnion f := by
    intro x h'
    obtain ⟨ha,hc⟩ := mem_marks.mp h'
    obtain ⟨i,r,z⟩ := h x hc
    have low : i < k/2 := by
      by_contra! p
      have l : N (c*k) ≤ ∑ j ∈ Finset.range ((2*i+2)^2+1), N j :=
        Finset.single_le_sum (f:=N) (fun _ _ => Nat.zero_le _)
          (Finset.mem_range.mpr (by
            have m1 : c ≤ 2*i+2 := by unfold k at p;omega
            have m2 : k ≤ 2*i+2 := by omega
            rw [pow_two]
            exact Nat.lt_succ_of_le (Nat.mul_le_mul m1 m2)))
      unfold T at r
      omega
    exact Finset.mem_biUnion.mpr ⟨i,Finset.mem_range.mpr low,z⟩
  have ub : (marks Y (N (c*k))).card ≤ (k/2)*2 :=
    ((Finset.card_le_card st).trans Finset.card_biUnion_le).trans
      ((Finset.sum_le_sum (fun i _ => w i)).trans (by simp))
  omega

end
end Erdos332.Flux.Score

namespace Erdos332.Flux.Score
open Finset Filter
open scoped Classical
noncomputable section
set_option autoImplicit false
open Set Law MeasureTheory Topology

theorem apply_plan (q : ℕ → ℕ) (ρ : ℕ → ℝ)
    (lo : 2 ≤ q 0) (grow : ∀ i, (q i)^3 ≤ q (i+1))
    (p : ∀ i, 0 < ρ i) (decr : Antitone ρ) (null : Tendsto ρ atTop (𝓝 0))
    (inf : Tendsto (fun J => ∑ i ∈ Finset.range J, (ρ i)^3) atTop atTop) :
    ∃ N : ℕ → ℕ, ∀ᵐ z ∂law.prod law, 1/500 ≤ z.1 → z.1 ≤ 1/499 →
      let X := data q ρ z.1 z.2
      (Fixed N X 47 1 ∧ Width X 47) ∧
      (∃ Y ⊆ X, D_A Y = D_A X ∧ ¬ Proposed N Y) ∧
      ∀ m : ℕ, 0 < m → ∀ K : ℝ, 0 ≤ K → K < 16*m → ∀ A : Set ℕ,
        (∀ R : ℝ, K < R → ∀ᶠ J in atTop,
          (flips A X (q J) : ℝ) ≤ R * ∑ i ∈ Finset.range J, (ρ i)^3) →
        Fixed N A 47 m ∧ Proposed N A ∧
          HasBoundedGaps (D_A A) ∧ Width A (m*47) := by
  obtain ⟨N,b,g⟩ := Schedule.apply_plan q ρ lo grow p decr null inf
  refine ⟨N,?_⟩
  filter_upwards [g] with z h
  intro l r X
  obtain ⟨i,_,u⟩ := h l r
  refine ⟨⟨of_schedule i.1,i.2⟩,subword N X,?_⟩
  intro m mp K k d A a
  obtain ⟨j,_,s,w⟩ := u m mp K k d A a
  exact ⟨of_schedule j,⟨47,m,of_schedule j⟩,s,w⟩

end
end Erdos332.Flux.Score

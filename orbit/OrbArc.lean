import OrbOrbit

namespace Erdos332.Orbit
open scoped Classical
set_option autoImplicit false

variable {r n m p : ℕ} {u : ℕ → Bool}

def hit (u : ℕ → Bool) (d : ℕ) := ∃ i, u i = true ∧ u (i+d) = true

def covers (u : ℕ → Bool) (p m : ℕ) :=
  ∀ j < p, ∃ d, j ≤ d ∧ d < j+m ∧ ∃ i < p, u i = true ∧ u (i+d) = true

theorem hit.reflect (hu : repeats u p) (h : hit u n) (hl : n ≤ p) : hit u (p-n) := by
  obtain ⟨i,hi,hj⟩ := h
  exact ⟨i+n,hj,by rw [add_assoc,Nat.add_sub_of_le hl,hu,hi]⟩

theorem hit.finite (hu : repeats u p) (hp : 0 < p) (h : hit u n) :
    ∃ i < p, u i = true ∧ u (i+n) = true := by
  obtain ⟨j,hj,hk⟩ := h
  refine ⟨j%p,Nat.mod_lt _ hp,(hu.reduce _).symm.trans hj,?_⟩
  rw [hu.reduce (j%p+n),Nat.mod_add_mod,←hu.reduce,hk]

theorem half_circle (hr : 0 < r) (hu : repeats u (r+r)) (ht : hit u r)
    (hh : ∀ t, t+m ≤ r → ∃ d, t ≤ d ∧ d < t+m ∧ hit u d) :
    covers u (r+r) m := by
  have hp : 0 < r+r := by omega
  have hx : hit u (r+r) := by
    obtain ⟨i,h,_⟩ := ht
    exact ⟨i,h,by rw [hu,h]⟩
  intro j hj
  by_cases hjm : j+m ≤ r
  · obtain ⟨d,h1,h2,h3⟩ := hh _ hjm
    exact ⟨d,h1,h2,h3.finite hu hp⟩
  by_cases hjr : j ≤ r
  · exact ⟨r,hjr,by omega,ht.finite hu hp⟩
  by_cases hj2 : r+r < j+m
  · exact ⟨r+r,hj.le,hj2,hx.finite hu hp⟩
  obtain ⟨d,h1,h2,h3⟩ := hh (r+r+1-(j+m)) (by omega)
  exact ⟨r+r-d,by omega,by omega,(h3.reflect hu (by omega)).finite hu hp⟩

theorem covers.every (h : covers u p m) (hp : 0 < p) (hu : repeats u p) (t : ℕ) :
    ∃ d, t ≤ d ∧ d < t+m ∧ hit u d := by
  obtain ⟨d,hd,he,i,_,ha,hb⟩ := h (t%p) (Nat.mod_lt _ hp)
  have := Nat.mod_add_div t p
  exact ⟨d+p*(t/p),by omega,by omega,i,ha,by rw [←add_assoc,hu.many,hb]⟩

variable {V : Type} {E : V → V → Prop} {z : ℕ → V}

def demand (E : V → V → Prop) (b : V → Bool) (m : ℕ) :=
  ∀ t : ℕ, ∃ d, t ≤ d ∧ d < t+m ∧ ∃ x y, b x = true ∧ b y = true ∧ link E x y d

theorem universal.equates (h : universal E r z) (hr : 0 < r)
    (b : V → Bool) (m : ℕ) : demand E b m ↔ covers (b ∘ z) (r+r) m := by
  have hp : repeats (b ∘ z) (r+r) := fun i => congrArg b (h.1 i)
  constructor
  · intro hd
    obtain ⟨_,_,_,x,_,hx,_⟩ := hd 0
    obtain ⟨i,hi,hi'⟩ := h.2.2.2 x
    refine half_circle hr hp ⟨i,(congrArg b hi).trans hx,(congrArg b hi').trans hx⟩ ?_
    intro t ht
    obtain ⟨d,h1,h2,v,w,hv,hw,hl⟩ := hd t
    obtain ⟨j,hj,hj'⟩ := h.2.2.1 v w d (by omega) hl
    exact ⟨d,h1,h2,j,(congrArg b hj).trans hv,(congrArg b hj').trans hw⟩
  intro hc t
  obtain ⟨d,h1,h2,i,hi,hj⟩ := hc.every (by omega) hp t
  exact ⟨d,h1,h2,z i,z (i+d),hi,hj,link.on_word h.2.1 i d⟩

end Erdos332.Orbit

import CountWindow

/-! No digit predicates occur in 'tail' and 'net'. -/
namespace Erdos332.Counts
open Set Erdos332.Patch Erdos332.Probe
open scoped Classical
noncomputable section
set_option autoImplicit false

variable {ι α : Type} {c : ℕ → ι} {d k : ℕ} {u v p q : Vec ι} {z : ℤ}

abbrev Grid (ι : Type) := ι → ℤ

def delta (p q : Vec ι) : Grid ι := fun i => (p i : ℤ)-q i

def tail (S : Set (Vec ι)) : Set (Grid ι) :=
  {s | ∀ N : ℕ, ∃ a ∈ S, ∃ b ∈ S, (∀ i, N ≤ a i ∧ N ≤ b i) ∧ delta a b=s}

def net (U : Set (Grid ι)) :=
  ∃ K : ℕ, ∀ x : Grid ι, ∃ y ∈ U, ∀ i, -(K:ℤ) ≤ y i-x i ∧ y i-x i ≤ (K:ℤ)

theorem delta_add (p q u v : Vec ι) :
    delta (p+u) (q+v) = delta p q + delta u v := by
  funext i
  simp only [delta,Pi.add_apply]
  omega

theorem Rep.unique (h : Rep c d z p q) (g : Rep c k z u v) : delta p q=delta u v := by
  obtain ⟨x,y,hx,hy,e⟩ := h.realizePair
  obtain ⟨w,rfl,rfl⟩ := (g.more (show k ≤ d+k by omega)).force
    (widen hx (by omega)) (widen hy (by omega)) e
  funext i
  simp only [delta,Pi.add_apply]
  omega

theorem Rep.low (h : Rep c d z p q) (i : ι) :
    -(↑(3^d:ℕ):ℤ) ≤ delta p q i ∧ delta p q i ≤ ↑(3^d:ℕ) := by
  obtain ⟨x,y,hx,hy,_⟩ := h.realizePair
  have := shortFan (inFan hx)
  have := shortFan (inFan hy)
  have := count_le hx i
  have := count_le hy i
  unfold delta
  omega

variable [Fintype ι]

theorem deep_iff (S : Set (Vec ι)) (p q : Vec ι) : deep S p q ↔ delta p q ∈ tail S := by
  constructor
  · intro h n
    obtain ⟨t,ht,hp,hq⟩ := h n
    refine ⟨p+t,hp,q+t,hq,fun i => ?_,?_⟩
    · simp only [Pi.add_apply]
      have := ht i
      omega
    · funext i
      simp only [delta,Pi.add_apply]
      omega
  · intro h n
    obtain ⟨B,hB⟩ := (Set.finite_range p).bddAbove
    obtain ⟨a,ha,b,hb,hc,e⟩ := h (B+n)
    let w : Vec ι := fun i => a i - p i
    have hu (i : ι) : n ≤ w i := by
      have hB' : p i ≤ B := hB ⟨i,rfl⟩
      have := (hc i).1
      unfold w
      omega
    have h₁ : p+w=a := by
      funext i
      have hB' : p i ≤ B := hB ⟨i,rfl⟩
      have := (hc i).1
      simp only [Pi.add_apply,w]
      omega
    have h₂ : q+w=b := by
      funext i
      have hB' : p i ≤ B := hB ⟨i,rfl⟩
      have := (hc i).1
      have eq := congrFun e i
      simp only [delta] at eq
      simp only [Pi.add_apply,w]
      omega
    exact ⟨w,hu,h₁.symm ▸ ha,h₂.symm ▸ hb⟩

theorem Rep.in_core (h : Rep c d z p q) (S : Set (Vec ι)) :
    z ∈ core c S ↔ delta p q ∈ tail S := by
  constructor
  · rintro ⟨_,u,v,g,hd⟩
    rw [h.unique g]
    exact (deep_iff S u v).mp hd
  · intro ht
    exact ⟨d,p,q,h,(deep_iff S _ _).mpr ht⟩

theorem high_any (hc : rich c) (d : ℕ) (x : Grid ι) :
    ∃ k s u v, delta u v=x ∧ ∀ z p q, Rep c d z p q → Rep c k (s+z) (p+u) (q+v) := by
  let u : Vec ι := fun i => (x i).toNat
  let v : Vec ι := fun i => (-x i).toNat
  obtain ⟨k,_,s,g⟩ := signs hc d u v
  refine ⟨k,s,u,v,?_,g⟩
  funext i
  simp only [delta,u,v]
  omega

theorem covers_grid (hc : rich c) (S : α → Set (Vec ι))
    (h : HasBoundedGaps {z | ∀ i, z ∈ core c (S i)}) : net {x | ∀ i, x ∈ tail (S i)} := by
  obtain ⟨M,_,hw⟩ := h
  let d := 2*M
  have hpow : 2*M < 3^d := Nat.lt_pow_self (n := d) (by decide : 1 < 3)
  refine ⟨3^d,?_⟩
  intro x
  obtain ⟨k,s,u,v,e,g⟩ := high_any hc d x
  obtain ⟨z,hz,h₁,h₂⟩ := hw s
  obtain ⟨p,q,hp⟩ := centered (d:=d) (z:=z-s) c (by omega) (by omega)
  have h' := g _ _ _ hp
  rw [show s+(z-s) = z by omega] at h'
  refine ⟨delta (p+u) (q+v),fun i => (h'.in_core _).mp (hz i),?_⟩
  intro i
  rw [delta_add,e,Pi.add_apply]
  have := hp.low i
  omega

end
end Erdos332.Counts

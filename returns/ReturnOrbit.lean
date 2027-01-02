import ReturnSupport

/-! No direct analysis of the spacing of recurring differences is used
for the positive theorem. Here we separately check which phases can occur. -/
namespace Erdos332.Returns
open Set Interlock Filter Topology
set_option autoImplicit false

def Slow (q : ℕ → ℕ) (ρ : ℕ → ℝ) (α : ℝ) : Set ℕ :=
  {p | ∃ j, Primary q ρ α j ∧ p = q j}
def Fast (q : ℕ → ℕ) (ρ : ℕ → ℝ) (α β : ℝ) : Set ℕ :=
  {n | Regular q ρ α β n}

variable {q : ℕ → ℕ} {ρ : ℕ → ℝ} {α β : ℝ} {d : ℤ}

theorem sample_eq (q : ℕ → ℕ) (ρ : ℕ → ℝ) (α β : ℝ) (h : ℕ) :
    Sample q ρ α β h = Overlay (Slow q ρ α) (Fast q ρ α β) h := by
  ext n
  constructor
  · rintro (⟨j,hj,b⟩|t)
    · exact Or.inl ⟨q j,⟨j,hj,rfl⟩,b⟩
    exact Or.inr t
  · rintro (⟨p,⟨j,w,rfl⟩,b⟩|t)
    · exact Or.inl ⟨j,w,b⟩
    exact Or.inr t

theorem slow_far (c : Clock q) : Far (Slow q ρ α) := by
  intro L
  obtain ⟨N,l⟩ := clock_far c L
  refine ⟨N,?_⟩
  rintro _ ⟨i,_,rfl⟩ _ ⟨j,_,rfl⟩
  exact l _ ⟨i,rfl⟩ _ ⟨j,rfl⟩

theorem hit_phase {p t : ℕ} {s : ℝ} (hm : Near (α*p) 0 s)
    (hs : Near (α*(p:ℝ)^2) 0 s) (ht : Near (α*(t:ℝ)^2) (1/2) (1/16))
    (eq : (t:ℤ)-p=d) :
    Near (α*(d:ℝ)^2) (1/2) (1/16+(2*|(d:ℝ)|+1)*s) := by
  obtain ⟨k,u⟩ := hm
  obtain ⟨l,v⟩ := hs
  obtain ⟨m,w⟩ := ht
  have e : (t:ℝ) = p+(d:ℝ) := by exact_mod_cast (show (t:ℤ) = p+d by omega)
  refine ⟨m-l-2*d*k,?_⟩
  have z := mul_le_mul_of_nonneg_left u.le (abs_nonneg (d:ℝ))
  rw [← abs_mul] at z
  rw [abs_lt] at v w ⊢
  rw [abs_le] at z
  rw [e] at w
  push_cast
  constructor <;> linarith only [v.1,v.2,w.1,w.2,z.1,z.2]

theorem allowed (c : Clock q) (e : Radii ρ)
    (a : Across (Slow q ρ α) (Fast q ρ α β) d)
    {r : ℝ} (v : 1/16 < r) : Near (α*(d:ℝ)^2) (1/2) r := by
  have small : Tendsto (fun j => (1:ℝ)/16+(2*|(d:ℝ)|+1)*ρ j) atTop (𝓝 (1/16)) := by
    simpa only [mul_zero,add_zero] using (e.2.2.const_mul (2*|(d:ℝ)|+1)).const_add (1/16)
  obtain ⟨i,h⟩ := eventually_atTop.mp (small.eventually (gt_mem_nhds v))
  obtain ⟨_,⟨j,hp,rfl⟩,t,ht,le,_,eq⟩ := a (q i)
  obtain ⟨k,b⟩ := hit_phase hp.1 hp.2 ht.2.2 eq
  exact ⟨k,b.trans (h j (c.1.le_iff_le.mp le))⟩

theorem shape (c : Clock q) (e : Radii ρ) (ap : Aperiodic β) {h : ℕ}
    (hd : d ∈ D_A (Sample q ρ α β h)) {r : ℝ} (v : 1/16 < r) :
    d=0 ∨ d=h ∨ d = -(h:ℤ) ∨ Near (α*(d:ℝ)^2) (1/2) r ∨
      Near (α*((d:ℝ)+h)^2) (1/2) r ∨ Near (α*((d:ℝ)-h)^2) (1/2) r := by
  rw [sample_eq] at hd
  rcases support (slow_far c) (regular_far e ap) hd with x|x|x|x|x|x|x
  · exact Or.inl x
  · exact Or.inr (Or.inl x)
  · exact Or.inr (Or.inr (Or.inl x))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (allowed c e x v))))
  · have := allowed c e x v
    push_cast at this
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl this))))
  · have := allowed c e x v
    rw [Int.cast_neg,neg_sq] at this
    exact Or.inr (Or.inr (Or.inr (Or.inl this)))
  · have := allowed c e x v
    push_cast at this
    rw [show (-(d:ℝ)+h)^2 = ((d:ℝ)-h)^2 by ring] at this
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr this))))

theorem no_delay (c : Clock q) (e : Radii ρ) (ap : Aperiodic β) :
    ¬ Test (Sample q ρ α β 0) := by
  rw [sample_eq]; exact isolated (slow_far c) (regular_far e ap)

end Erdos332.Returns

import TailGrid

namespace Erdos332.Quota.Law.Fixed.Inspection.Tail
set_option autoImplicit false

/-! No monotone observation length works for all good sets,
even with arbitrary translates and unbounded choice of fixed depth. -/

variable {F : ℕ → ℕ} {a b i j n u : ℕ}

def post (F : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | j+1 => post F j + j + 2 + F (post F j+j+2)

def edge (F : ℕ → ℕ) (n : ℕ) := post F n + n + 2
def site (F : ℕ → ℕ) (j x : ℕ) := x = post F j ∨ x = post F j + gap j
def dust (F : ℕ → ℕ) := {x : ℕ | ∃ j, site F j x}

theorem post_rule (F : ℕ → ℕ) (j : ℕ) : post F (j+1) = edge F j + F (edge F j) := rfl
theorem posts (F : ℕ → ℕ) : StrictMono (post F) := by
  apply strictMono_nat_of_lt_succ
  intro l
  rw [post_rule,edge]
  omega

theorem edges (F : ℕ → ℕ) : Monotone (edge F) := by
  intro p q hp
  have := (posts F).monotone hp
  unfold edge
  omega

theorem dust_full (F : ℕ → ℕ) : D_A (dust F) = Set.univ := by
  have hpos (d : ℕ) (hd : 0 < d) : (d : ℤ) ∈ D_A (dust F) := by
    apply (mem_iff _ _).mpr
    intro N
    let j := Nat.pair (d-1) N
    have hu : N ≤ post F j := (Nat.right_le_pair ..).trans ((posts F).id_le j)
    have he : gap j = d := by rw [gap,(digits ..).1];omega
    exact ⟨post F j + gap j,post F j,⟨j,Or.inr rfl⟩,⟨j,Or.inl rfl⟩,by omega,hu,by omega⟩
  apply Set.eq_univ_of_forall
  intro z
  rcases lt_trichotomy z 0 with hz|hz|hz
  · have hh := symmetry _ (hpos (-z).toNat (by omega))
    rwa [show -(((-z).toNat : ℤ)) = z by omega] at hh
  · rw [hz]; exact width_zero (hpos 1 (by decide))
  have hh := hpos z.toNat (by omega)
  rwa [show (z.toNat : ℤ) = z by omega] at hh

def visible (F : ℕ → ℕ) (u n i a : ℕ) :=
  site F i a ∧ u+edge F n ≤ a ∧ a < u+F (edge F n)

theorem one_site (hf : Monotone F) (ha : visible F u n i a)
    (hb : visible F u n j b) : i = j := by
  have no (x y v w : ℕ) (h1 : visible F u n v x) (h2 : visible F u n w y)
      (h : v < w) : False := by
    obtain ⟨hx,hxl,_⟩ := h1
    have he : x < edge F v := by
      have := left_small v
      unfold edge
      rcases hx with rfl|rfl
      · omega
      unfold gap
      omega
    have hv : n ≤ v := by
      by_contra! hnv
      have := edges F hnv.le
      omega
    have hu := hf (edges F hv)
    have hh := (posts F).monotone (show v+1 ≤ w from h)
    rw [post_rule] at hh
    obtain ⟨hy,_,hyh⟩ := h2
    rcases hy with rfl|rfl <;> omega
  exact le_antisymm (le_of_not_gt (no b a j i hb ha)) (le_of_not_gt (no a b i j ha hb))

theorem sparse_window (hf : Monotone F) {t m : ℕ} (ht : 3 ≤ t) :
    ¬stripe (trim (dust F) (u+edge F n)) (u+F (edge F n)) t m := by
  rintro ⟨x,⟨hx,hg⟩,_⟩
  have get (l : ℕ) (hl : l < t) : ∃ r, visible F u n r (x l) := by
    obtain ⟨_,h1,h2,j',h3⟩ := hx l hl
    exact ⟨j',h3,h2,by omega⟩
  obtain ⟨v,h0⟩ := get 0 (by omega)
  obtain ⟨w,h1⟩ := get 1 (by omega)
  obtain ⟨p,h2⟩ := get 2 (by omega)
  have := hg 0 1 (by decide) (by omega)
  have := hg 1 2 (by decide) (by omega)
  have he := one_site hf h0 h1
  have he' := one_site hf h0 h2
  subst w p
  rcases h0.1 with h|h <;> rcases h1.1 with h'|h' <;> rcases h2.1 with h''|h'' <;> omega

def three (i : ℕ) := if i = 0 then 0 else stairs (i+1)

theorem three_valid (k r : ℕ) (h : stairs (k+1) ≤ r) : valid k r three := by
  refine ⟨rfl,fun j hj => ?_⟩
  have : three (j+1) = stairs (j+1+1) := rfl
  rw [this]
  have hs : three j ≤ stairs (j+1) := by unfold three;split <;> omega
  exact ⟨cost_mono hs,(stairs_strict.monotone (show j+1+1 ≤ k+1 by omega)).trans h⟩

theorem no_deadline (hf : Monotone F) (k t : ℕ) :
    ∃ R ≥ t, ∀ v, ¬test (trim (dust F) (v+R)) (v+F R) k R := by
  let n' := t + stairs (k+1)
  have he : n' ≤ edge F n' := by unfold edge;omega
  refine ⟨edge F n',by unfold n' at *;omega,fun v h => ?_⟩
  obtain ⟨l,_,hl⟩ := h three (three_valid k _ (by unfold n' at *;omega))
  have hu : 3 ≤ three (l+1) :=
    le_trans (show 3 ≤ stairs 2 by decide) (stairs_strict.monotone (show 2 ≤ l+1+1 by omega))
  exact sparse_window hf hu hl

theorem strict_lift : unlimited (dust horizon) ∧ ¬lifted (dust horizon) := by
  have hf : Monotone horizon := by
    intro v w h
    exact anchors.monotone (Nat.pow_le_pow_left (Nat.mul_le_mul_left 2 h) _)
  have hu : unlimited (dust horizon) := (exact _).mpr ⟨1,by decide,fun z =>
    ⟨z,by rw [dust_full];trivial,le_rfl,by omega⟩⟩
  refine ⟨hu,?_⟩
  rintro ⟨l,t,h⟩
  obtain ⟨r,hr,hn⟩ := no_deadline hf l t
  obtain ⟨v,hv⟩ := h r hr
  exact hn v hv

end Erdos332.Quota.Law.Fixed.Inspection.Tail

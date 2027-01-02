import ReturnJoint

/-! A certificate for arbitrary starting phase and slope.
All inequalities on the certificates themselves are integral. -/
namespace Erdos332.Returns
set_option autoImplicit false
noncomputable section

def Band (a : ℝ) : Prop := 1/500 ≤ a ∧ a ≤ 1/499
def Slab (x : ℝ) (l u : ℤ) := (l:ℝ) ≤ 1000000*x ∧ 1000000*x ≤ u

def cap (l u m : ℤ) : ℤ := (if 0 ≤ m then u else l) * m

theorem cap_bound {l u m : ℤ} {x : ℝ} (p : (l:ℝ) ≤ x) (q : x ≤ u) :
    x * m ≤ (cap l u m : ℝ) := by
  unfold cap
  split
  · push_cast
    exact mul_le_mul_of_nonneg_right q (show (0:ℝ) ≤ m by exact_mod_cast ‹0 ≤ m›)
  · push_cast
    exact mul_le_mul_of_nonpos_right p (by exact_mod_cast (not_le.mp ‹¬ 0 ≤ m›).le)

def dom (l u m n : ℤ) := 499 * cap l u m + cap 998000 1000000 n

theorem dom_bound {a b : ℝ} {l u : ℤ} (ha : Band a) (hb : Slab b l u) (m n : ℤ) :
    499000000 * (b*m + a*n) ≤ (dom l u m n:ℝ) := by
  have v := cap_bound (m:=m) hb.1 hb.2
  have w := cap_bound (x:=499000000*a) (m:=n) (l:=998000) (u:=1000000)
    (by push_cast; linarith [ha.1]) (by push_cast; linarith [ha.2])
  unfold dom
  push_cast
  linarith only [v,w]

def angleAt (a b x : ℝ) (i : ℤ) := x + b*i + a*(i:ℝ)^2
def close (a b x : ℝ) (K : ℤ → ℤ) :=
  ∀ i : ℤ, -23 ≤ i → i ≤ 23 → |angleAt a b x i - K i| ≤ 7/16

def Edge (l u i j w : ℤ) : Bool :=
  decide (-23 ≤ i ∧ i ≤ 23 ∧ -23 ≤ j ∧ j ≤ 23 ∧
    dom l u (j-i) (j^2-i^2) + 436625000 < 499000000 * (w+1))

variable {a b x : ℝ} {K : ℤ → ℤ} {l u i j w : ℤ}

theorem inequality (ha : Band a) (hb : Slab b l u) (h : close a b x K)
    (e : Edge l u i j w = true) : K j - K i ≤ w := by
  obtain ⟨hl,hu,jl,ju,t⟩ := of_decide_eq_true e
  have z : ((dom l u (j-i) (j^2-i^2)):ℝ) + 436625000 < 499000000 * ((w:ℝ)+1) := by
    exact_mod_cast t
  have s := dom_bound ha hb (j-i) (j^2-i^2)
  have f := (abs_le.mp (h i hl hu)).2
  have g := (abs_le.mp (h j jl ju)).1
  unfold angleAt at f g
  push_cast at s
  have v : (K j:ℝ) - K i < (w:ℝ)+1 := by linarith only [f,g,s,z]
  have r : K j - K i < w+1 := by exact_mod_cast v
  omega

def pathOK (l u start : ℤ) : ℤ → ℤ → List (ℤ × ℤ) → Bool
  | i,c,[] => decide (i = start ∧ c < 0)
  | i,c,(j,w)::xs => Edge l u i j w && pathOK l u start j (c+w) xs

theorem impossible (ha : Band a) (hb : Slab b l u) (h : close a b x K)
    (start i c : ℤ) (xs : List (ℤ × ℤ)) (r : K i - K start ≤ c)
    (e : pathOK l u start i c xs = true) : False := by
  induction xs generalizing i c with
  | nil =>
    simp [pathOK] at e
    obtain ⟨rfl,_⟩ := e
    omega
  | cons z xs ih =>
    obtain ⟨j,w⟩ := z
    rw [pathOK,Bool.and_eq_true] at e
    have := inequality ha hb h e.1
    exact ih j (c+w) (by omega) e.2

abbrev Strip := ℤ × ℤ × List (ℤ × ℤ)

def coverOK (top : ℤ) : ℤ → List Strip → Bool
  | l, [] => decide (top = l)
  | l, (u,start,xs)::cs => pathOK l u start start 0 xs && coverOK top u cs

def Excludes (l u : ℤ) : Prop :=
  ∀ (a b x : ℝ) (K : ℤ → ℤ), Band a → Slab b l u → close a b x K → False

theorem checked (l u : ℤ) (cs : List Strip) (step : l < u)
    (good : coverOK u l cs = true) : Excludes l u := by
  intro a b x K ha hb h
  have aux : ∀ (cuts : List Strip) (m : ℤ), coverOK u m cuts = true →
      (m:ℝ) ≤ 1000000*b → m ≠ u → False := by
    intro cuts
    induction cuts with
    | nil =>
      intro m g _ ne
      simp [coverOK] at g
      exact ne g.symm
    | cons part cs ih =>
      intro m g le _
      obtain ⟨v,start,xs⟩ := part
      rw [coverOK,Bool.and_eq_true] at g
      rcases le_or_gt (1000000*b) (v:ℝ) with p|p
      · exact False.elim (impossible ha (show Slab b m v from ⟨le,p⟩) h start start 0 xs (by omega) g.1)
      · have : (v:ℝ) < u := lt_of_lt_of_le p hb.2
        have ne : v ≠ u := by exact_mod_cast this.ne
        exact ih v g.2 p.le ne
  exact aux cs l good hb.1 step.ne

theorem Excludes.glue {m : ℤ} (g : Excludes l m) (t : Excludes m u) : Excludes l u := by
  intro a b x K ha hb h
  rcases le_total (1000000*b) (m:ℝ) with le|le
  · exact g a b x K ha ⟨hb.1,le⟩ h
  exact t a b x K ha ⟨le,hb.2⟩ h

end
end Erdos332.Returns

import PowerNode

noncomputable section
namespace Erdos332.Power
open Set
namespace Node

def lower (r : Node) : ℝ := r.p / (r.q : ℝ)
def upper (r : Node) : ℝ := r.u / (r.v : ℝ)
variable {r : Node} {k i d : ℕ}

lemma edges (h : r.Good k i) : 1 ≤ r.lower ∧ r.lower ≤ r.upper := by
  have hq : (0 : ℝ) < r.q := by exact_mod_cast h.pos
  have hv : (0 : ℝ) < r.v := by exact_mod_cast h.aux
  unfold lower upper
  constructor
  · rw [one_le_div hq]
    exact_mod_cast h.lo
  · apply (div_le_div_iff₀ hq hv).mpr
    exact_mod_cast (show r.p*r.v ≤ r.u*r.q by rw [h.det]; omega)

lemma nests (h : r.Good k i) (c : r.Cost k d) :
    r.lower ≤ (r.step k d).lower ∧ (r.step k d).upper ≤ r.upper := by
  have hq : (0 : ℝ) < r.q := by exact_mod_cast h.pos
  have hv : (0 : ℝ) < r.v := by exact_mod_cast h.aux
  have sq : (0 : ℝ) < (r.step k d).q := by exact_mod_cast (good_step h c).pos
  have sv : (0 : ℝ) < (r.step k d).v := by exact_mod_cast (good_step h c).aux
  constructor
  · apply (div_le_div_iff₀ hq sq).mpr
    exact_mod_cast (show r.p*(r.step k d).q ≤ (r.step k d).p*r.q by rw [lower_det h]; omega)
  · apply (div_le_div_iff₀ sv hv).mpr
    suffices (r.step k d).u*r.v ≤ r.u*(r.step k d).v by exact_mod_cast this
    simp only [step]
    nlinarith only [congrArg (fun x => (r.weight k d - 1)*x) h.det,
                     Nat.zero_le (r.weight k d - 1)]

lemma discrepancy (h : r.Good k i) (c : r.Cost k d) {β : ℝ}
    (b : β ∈ Icc (r.step k d).lower (r.step k d).upper) :
    1 ≤ (β*r.q - r.p)*(r.step k d).q ∧
    (β*r.q - r.p)*(r.step k d).v ≤ 1 := by
  have hq : (0 : ℝ) < r.q := by exact_mod_cast h.pos
  have sq : (0 : ℝ) < (r.step k d).q := by exact_mod_cast (good_step h c).pos
  have sv : (0 : ℝ) < (r.step k d).v := by exact_mod_cast (good_step h c).aux
  have hl : ((r.step k d).p:ℝ)*r.q = (r.p:ℝ)*(r.step k d).q+1 := by exact_mod_cast lower_det h d
  have hu : ((r.step k d).u:ℝ)*r.q = (r.p:ℝ)*(r.step k d).v+1 := by exact_mod_cast upper_det h d
  constructor
  · nlinarith only [hl,mul_le_mul_of_nonneg_right ((div_le_iff₀ sq).mp b.1) hq.le]
  · nlinarith only [hu,mul_le_mul_of_nonneg_right ((le_div_iff₀ sv).mp b.2) hq.le]

end Node
open Node
variable {k : ℕ} {d : ℕ → ℕ}

def beta (k : ℕ) (d : ℕ → ℕ) : ℝ := ⨆ i : ℕ, (state k d i).lower

lemma contained (hk : 3 ≤ k) (hd : admissible d) (i : ℕ) :
    beta k d ∈ Icc (state k d i).lower (state k d i).upper := by
  have hl : Monotone fun j => (state k d j).lower := by
    apply monotone_nat_of_le_succ
    intro j
    have H := state_good hk hd j
    exact (nests H (cost H (hd j) hk)).1
  have hu : Antitone fun j => (state k d j).upper := by
    apply antitone_nat_of_succ_le
    intro j
    have H := state_good hk hd j
    exact (nests H (cost H (hd j) hk)).2
  have hu' : ∀ j, (state k d j).lower ≤ (state k d i).upper := by
    intro j
    have e := (edges (state_good hk hd (max i j))).2
    exact (hl (le_max_right i j)).trans (e.trans (hu (le_max_left i j)))
  exact ⟨le_ciSup (f := fun j => (state k d j).lower)
    (show BddAbove (range fun j => (state k d j).lower) from
      ⟨(state k d i).upper,by rintro _ ⟨j,rfl⟩; exact hu' j⟩) i,ciSup_le hu'⟩

lemma one_beta (hk : 3 ≤ k) (hd : admissible d) : 1 ≤ beta k d :=
  (edges (state_good hk hd 0)).1.trans (contained hk hd 0).1

end Erdos332.Power

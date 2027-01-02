import Flux
import Mathlib.Topology.Baire.LocallyCompactRegular

/-! A closed set of permitted records around one source. The stronger
prefix bound (at every cutoff) will let us work on a Baire space. -/
namespace Erdos332.Barrier
open MeasureTheory Set Filter Topology Flux Flux.Law
open scoped Classical
set_option autoImplicit false
noncomputable section

def Box (q : ℕ → ℕ) (X : Set ℕ) (v : ℕ → ℝ) (A : Set ℕ) :=
  (∀ i, i ∈ A → i ∈ X) ∧ ∀ j, (damage q X A j:ℝ) ≤ 24*v j

def tapes (q : ℕ → ℕ) (X : Set ℕ) (v : ℕ → ℝ) :=
  {w | Box q X v (tape w)}

def record (A : Set ℕ) : ℕ → Bool := fun i => decide (i ∈ A)

theorem read_back (A : Set ℕ) : tape (record A) = A := by
  ext i
  simp [tape,record]

variable {q N b : ℕ → ℕ} {X A Y : Set ℕ} {v ρ : ℕ → ℝ} {M t : ℕ}

theorem tapes_closed (q : ℕ → ℕ) (X : Set ℕ) (v : ℕ → ℝ) :
    IsClosed (tapes q X v) := by
  unfold tapes Box
  rw [ofPred_and,ofPred_forall,ofPred_forall]
  refine IsClosed.inter (isClosed_iInter ?_) ?_
  · intro j
    have e : {w | j ∈ tape w → j ∈ X} =
        {w | j ∈ marks (tape w) j → j ∈ X} := by
      ext w
      simp only [mem_ofPred_eq,mem_marks,le_refl,true_and]
    rw [e]
    exact finite_closed j (fun S => j ∈ S → j ∈ X)
  exact isClosed_iInter fun j => finite_closed (q j-1)
    (fun S => ((edits (marks X (q j-1)) S).card:ℝ) ≤ 24*v j)

theorem starts (p : ∀ i, 0 ≤ v i) (q : ℕ → ℕ) (X : Set ℕ) :
    record X ∈ tapes q X v := by
  change Box q X v (tape (record X))
  rw [read_back]
  refine ⟨fun _ h => h,?_⟩
  intro j
  simpa [damage,edits] using mul_nonneg (by norm_num : (0:ℝ) ≤ 24) (p j)

theorem pass (p : ∀ i, 0 ≤ v i) (r : Protect q N b X v) (a : Box q X v A) :
    Scheduled N b A 47 2 ∧ Width A 94 := by
  have t := r 2 (by decide) 24 (by norm_num) (by norm_num) A
    (fun R h => Eventually.of_forall (fun i =>
      (a.2 i).trans (mul_le_mul_of_nonneg_right h.le (p i))))
  exact ⟨t,t.test.width⟩

def splice (A X Y : Set ℕ) (M t : ℕ) : Set ℕ :=
  {x | if x ≤ M then x ∈ A else if x < t then x ∈ X else x ∈ Y}

theorem early (d : Cubic q) (A X Y : Set ℕ) (M : ℕ) {j : ℕ} (u : j < t) :
    damage q X (splice A X Y M (q t)) j ≤ damage q X A j := by
  apply Finset.card_le_card
  intro x h
  have b : x ≤ q j - 1 := by
    rcases Finset.mem_union.mp h with k|k <;> exact (mem_marks.mp (Finset.mem_sdiff.mp k).1).1
  have l := d.mono u
  have z : x < q t := by omega
  by_cases r : x ≤ M
  · simpa only [edits,Finset.mem_union,Finset.mem_sdiff,mem_marks,
      splice,mem_ofPred_eq,ite_eq_left r] using h
  simp [edits,Finset.mem_sdiff,mem_marks,splice,r,z] at h
  exact (h.2 h.1.1 h.1.2).elim

theorem late_cost (q : ℕ → ℕ) (A X Y : Set ℕ) (M t j : ℕ) :
    damage q X (splice A X Y M t) j ≤ damage q X Y j + (M+1) := by
  let R := q j-1
  have st : edits (marks X R) (marks (splice A X Y M t) R) ⊆
      edits (marks X R) (marks Y R) ∪ Finset.range (M+1) := by
    intro x h
    by_cases b : x ≤ M
    · exact Finset.mem_union.mpr (Or.inr (Finset.mem_range.mpr (by omega)))
    apply Finset.mem_union.mpr
    left
    by_cases r : x < t
    · simp [edits,Finset.mem_sdiff,mem_marks,splice,b,r] at h
      exact (h.2 h.1.1 h.1.2).elim
    simpa only [edits,Finset.mem_union,Finset.mem_sdiff,mem_marks,
      splice,mem_ofPred_eq,ite_eq_right b,ite_eq_right r] using h
  exact (Finset.card_le_card st).trans ((Finset.card_union_le _ _).trans (by simp [R,damage]))

end
end Erdos332.Barrier

/-! Any committed finite record has an extension omitting any one
specified recurring distance while staying in the same box. -/
namespace Erdos332.Barrier
open MeasureTheory Set Filter Topology Flux Flux.Law
open scoped Classical
set_option autoImplicit false
noncomputable section

variable {q N b : ℕ → ℕ} {X A Y : Set ℕ} {v ρ : ℕ → ℝ} {M t d : ℕ}

theorem extension (g : Cubic q) (h : Tendsto v atTop atTop)
    (u : CanRemove q X v 16) (a : Box q X v A) (M d : ℕ) :
    ∃ B, Box q X v B ∧ (∀ x ≤ M, x ∈ B ↔ x ∈ A) ∧ ((d:ℤ)+1) ∉ D_A B := by
  obtain ⟨Y,y,c,miss⟩ := u {d}
  have e := c 17 (by simp;norm_num)
  obtain ⟨t,k⟩ := eventually_atTop.mp
    (e.and (h.eventually (eventually_ge_atTop ((M:ℝ)+1))))
  let B := splice A X Y M (q t)
  refine ⟨B,?_,fun x l => by simp [B,splice,l],?_⟩
  · refine ⟨?_,?_⟩
    · intro i hi
      change (if i ≤ M then i ∈ A else if i < q t then i ∈ X else i ∈ Y) at hi
      split_ifs at hi
      · exact a.1 i hi
      · exact hi
      · exact y hi
    intro j
    rcases lt_or_ge j t with l|l
    · exact (Nat.cast_le.mpr (early g _ _ _ _ l)).trans (a.2 j)
    obtain ⟨s,w⟩ := k j l
    have r : (damage q X B j:ℝ) ≤ damage q X Y j + ((M+1:ℕ):ℝ) :=
      by exact_mod_cast late_cost q A X Y M (q t) j
    push_cast at r
    linarith
  intro o
  apply miss d (by simp)
  have tail : ∀ x ≥ q t+M+1, x ∈ B → x ∈ Y := by
    intro x p
    simp [B,splice,show ¬ x ≤ M by omega,show ¬ x < q t by omega]
  rw [mem_iff] at o ⊢
  intro R
  obtain ⟨x,y,hx,hy,l,r,z⟩ := o (q t+M+1+R)
  exact ⟨x,y,tail x (by omega) hx,tail y (by omega) hy,by omega,by omega,z⟩

end
end Erdos332.Barrier

/-! No countable family of closed tests can cover this compact space
while specifying one positive recurring difference on each test. -/
namespace Erdos332.Barrier
open MeasureTheory Set Filter Topology Flux Flux.Law
open scoped Classical
set_option autoImplicit false
noncomputable section

variable {q N b : ℕ → ℕ} {X A Y : Set ℕ} {v ρ : ℕ → ℝ} {M t d : ℕ}

theorem can_avoid (g : Cubic q) (h : Tendsto v atTop atTop)
    (u : CanRemove q X v 16) (w : tapes q X v) (d : ℕ) :
    ∃ f : ℕ → tapes q X v, Tendsto f atTop (𝓝 w) ∧
      ∀ i, ((d:ℤ)+1) ∉ D_A (tape (f i).val) := by
  choose B a z k using fun M => extension g h u (A:=tape w.val) w.property M d
  let f : ℕ → tapes q X v := fun i =>
    ⟨record (B i),by change Box q X v (tape (record (B i)));rw [read_back];exact a i⟩
  refine ⟨f,tendsto_subtype_rng.mpr (tendsto_pi_nhds.mpr ?_),?_⟩
  · intro j
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop j] with i t
    change w.val j = record (B i) j
    simp [record,z i j t,tape]
  intro i
  change _ ∉ D_A (tape (record (B i)))
  rw [read_back]
  exact k i

def Uncovered (q : ℕ → ℕ) (X : Set ℕ) (v : ℕ → ℝ) :=
  ∀ C : ℕ → Set (tapes q X v), (∀ i, IsClosed (C i)) →
    (∀ i, ∃ d : ℕ, ∀ w ∈ C i, ((d:ℤ)+1) ∈ D_A (tape w.val)) →
    ∃ w, ∀ i, w ∉ C i

theorem no_cover (g : Cubic q) (h : Tendsto v atTop atTop)
    (u : CanRemove q X v 16) (p : ∀ i, 0 ≤ v i) : Uncovered q X v := by
  have : Nonempty (tapes q X v) := ⟨⟨record X,starts p q X⟩⟩
  let : CompactSpace (tapes q X v) := isCompact_iff_compactSpace.mp (tapes_closed q X v).isCompact
  have : BaireSpace (tapes q X v) := BaireSpace.of_t2Space_locallyCompactSpace
  intro C hc r
  have dd : ∀ i, Dense (C i)ᶜ := by
    intro i w
    obtain ⟨d,k⟩ := r i
    obtain ⟨f,t,u⟩ := can_avoid g h u w d
    exact mem_closure_of_tendsto t (Eventually.of_forall fun j => fun z => u j (k _ z))
  obtain ⟨x,hx⟩ := (dense_iInter_of_isOpen (fun i => (hc i).isOpen_compl) dd).nonempty
  exact ⟨x,mem_iInter.mp hx⟩

end
end Erdos332.Barrier

namespace Erdos332.Barrier
open MeasureTheory Set Filter Topology Flux Flux.Law
open scoped Classical
set_option autoImplicit false
noncomputable section

theorem obstruction {q : ℕ → ℕ} {ρ : ℕ → ℝ}
    (d : Cubic q) (e : Returns.Radii ρ) (inf : Diverges ρ) :
    ∃ N b : ℕ → ℕ, ∀ᵐ α ∂law, Returns.Band α → ∀ᵐ β ∂law,
      let X := data q ρ α β
      IsCompact (tapes q X (scale ρ)) ∧ (tapes q X (scale ρ)).Nonempty ∧
        (∀ w ∈ tapes q X (scale ρ), Scheduled N b (tape w) 47 2 ∧ Width (tape w) 94) ∧
        Uncovered q X (scale ρ) := by
  have := finite_law
  obtain ⟨N,b,g⟩ := fixed_plan d e inf
  have p : ∀ j, 0 ≤ scale ρ j :=
    fun j => Finset.sum_nonneg fun i _ => pow_nonneg (e.1 _).le _
  refine ⟨N,b,?_⟩
  filter_upwards [Measure.ae_ae_of_ae_prod g,blind d e inf] with a z t
  intro w
  filter_upwards [z,t w] with y h k
  intro X
  have r : Protect q N b X (scale ρ) := h w
  exact ⟨(tapes_closed _ _ _).isCompact,⟨_,starts p _ _⟩,
    fun _ l => pass p r l,no_cover d inf k.2.1 p⟩

end
end Erdos332.Barrier

import Patch

/-! A union of k differences of G-delta sets, defined on all characteristic
words. Each of the 2k tests uses an unbounded supply of finite evidence. -/
namespace Erdos332.Patch
open Set
open scoped Classical
noncomputable section
set_option autoImplicit false

def level (k : ℕ) (P : Set Tape) : Prop :=
  ∃ U V : ℕ → ℕ → Set Tape, (∀ i n, IsOpen (U i n)) ∧ (∀ i n, IsOpen (V i n)) ∧
    ∀ x, x ∈ P ↔ ∃ i < k, (∀ n, x ∈ U i n) ∧ ¬(∀ n, x ∈ V i n)

def certificate (k : ℕ) : Set Tape := {x | passes (ones x) k}

theorem seen {x : Tape} {n : ℕ} {W : Set ℕ} (h : W ∈ deck (ones x) n) :
    ∃ b : ℕ, ∀ y, agree b x y → W ∈ deck (ones y) n := by
  obtain ⟨hw,j,hj,rfl⟩ := h
  refine ⟨B n*j + B n + L n,fun y hy => ⟨hw,j,hj,?_⟩⟩
  have eq (a : ℕ) (ha : a < B n + L n) : B n*j + a ∈ ones y ↔ B n*j + a ∈ ones x := by
    unfold ones
    simp only [mem_ofPred_eq, hy _ (show B n*j + a < B n*j + B n + L n by omega)]
  ext u
  by_cases hu : u < B n + L n
  · have e : (∃ a < B n, B n*j + a ∈ ones y ∧ u ≤ a + L n) ↔
        (∃ a < B n, B n*j + a ∈ ones x ∧ u ≤ a + L n) := by
      exact exists_congr fun a => and_congr_right fun ha =>
        and_congr_left fun _ => eq a (by omega)
    simp only [patch,mem_ofPred_eq,e,eq _ hu]
  · exact iff_of_false (fun h => hu (offset h)) (fun h => hu (offset h))

theorem on_prefix {x : Tape} {n : ℕ} {F : Set (Set ℕ)} (hs : F ⊆ deck (ones x) n) :
    ∃ b : ℕ, ∀ y, agree b x y → F ⊆ deck (ones y) n := by
  have hh : ∀ W ∈ F, ∃ b : ℕ, ∀ y, agree b x y → W ∈ deck (ones y) n :=
    fun _ h => seen (hs h)
  choose! bound hbound using hh
  obtain ⟨b,hb⟩ := (((finite_deck _ n).subset hs).image bound).exists_le
  refine ⟨b,fun y hy W hw => hbound W hw y ?_⟩
  exact fun a ha => hy a (ha.trans_le (hb _ (mem_image_of_mem bound hw)))

def U (i N : ℕ) : Set Tape :=
  {x | ∃ n ≥ N, i+1 ≤ width (ones x) n}

def V (i m : ℕ) : Set Tape :=
  {x | ∃ n : ℕ, ∃ F ⊆ deck (ones x) n, i+1 ≤ F.ncard ∧ ¬ covers F n (m+1)}

theorem openU (i N : ℕ) : IsOpen (U i N) := by
  rw [isOpen_iff_forall_mem_open]
  rintro x ⟨n,hn,hs⟩
  obtain ⟨b,hb⟩ := on_prefix (x := x) (n := n) (Set.Subset.refl _)
  exact ⟨_,fun y hy => ⟨n,hn,le_trans hs (Set.ncard_le_ncard (hb y hy) (finite_deck _ _))⟩,
    cylinder_open b x,fun _ _ => rfl⟩

theorem openV (i m : ℕ) : IsOpen (V i m) := by
  rw [isOpen_iff_forall_mem_open]
  rintro x ⟨n,F,hs,hc,hn⟩
  obtain ⟨b,hb⟩ := on_prefix hs
  exact ⟨_,fun y hy => ⟨n,F,hb y hy,hc,hn⟩,cylinder_open b x,fun _ _ => rfl⟩

theorem bounded_records (x : Tape) (i : ℕ) :
    controlled (ones x) (i+1) ↔ ¬ (∀ m, x ∈ V i m) := by
  constructor
  · rintro ⟨M,hm,hc⟩ h
    obtain ⟨n,F,hs,hh,hbad⟩ := h (M-1)
    rw [Nat.sub_add_cancel hm] at hbad
    exact hbad (hc n F hs hh)
  · intro hn
    obtain ⟨m,hm⟩ := not_forall.mp hn
    refine ⟨m+1,Nat.succ_pos _,fun n F hs hc => ?_⟩
    exact by_contra fun h => hm ⟨n,F,hs,hc,h⟩

theorem upper_level (k : ℕ) : level k (certificate k) := by
  refine ⟨U,V,openU,openV,fun x => ?_⟩
  change passes (ones x) k ↔ _
  constructor
  · rintro ⟨r,hp,hk,ho,hc⟩
    cases r with
    | zero => omega
    | succ i => exact ⟨i,by omega,ho,(bounded_records x i).mp hc⟩
  · rintro ⟨i,hi,ho,hc⟩
    exact ⟨i+1,by omega,hi,ho,(bounded_records x i).mpr hc⟩

end
end Erdos332.Patch

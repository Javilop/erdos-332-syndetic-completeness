import LawChoice
import Mathlib.Order.Filter.Ultrafilter.Basic

/-! A homogeneous subsequence for a finite set of transition relations.
The nonconstructive choice is used only in the impossibility proof. -/
namespace Erdos332.Quota.Law
open Filter
set_option autoImplicit false

theorem pair_color {Q : Type} [Finite Q] (f : ℕ → ℕ → Q) :
    ∃ (h : ℕ → ℕ) (c : Q), StrictMono h ∧ ∀ i j, i < j → f (h i) (h j) = c := by
  let U := (hyperfilter ℕ).toFilter
  have he (i : ℕ) : ∃ c, ∀ᶠ n in U, f i n = c :=
    (Ultrafilter.eventually_exists_iff (P := fun c n => f i n = c)).mp
      (Eventually.of_forall fun _ => ⟨_,rfl⟩)
  choose color good using he
  obtain ⟨c,hc⟩ : ∃ c, ∀ᶠ n in U, color n = c :=
    (Ultrafilter.eventually_exists_iff (P := fun c n => color n = c)).mp
      (Eventually.of_forall fun _ => ⟨_,rfl⟩)
  have ex (K : ℕ) :
      ∃ n, K < n ∧ color n = c ∧ ∀ i ≤ K, f i n = color i := by
    have h1 : ∀ᶠ n in U, K < n := (eventually_gt_atTop K).filter_mono Nat.hyperfilter_le_atTop
    have h2 : ∀ᶠ n in U, ∀ i ∈ Set.Iic K, f i n = color i :=
      (eventually_all_finite (Set.finite_Iic K)).mpr fun i _ => good i
    exact (h1.and (hc.and h2)).exists
  choose pick h1 h2 h3 using ex
  let h : ℕ → ℕ := Nat.rec (pick 0) (fun _ m => pick m)
  have hi : StrictMono h := strictMono_nat_of_lt_succ fun i => h1 (h i)
  have hcolor (i : ℕ) : color (h i) = c := by
    cases i with
    | zero => exact h2 0
    | succ i => exact h2 (h i)
  refine ⟨h,c,hi,?_⟩
  intro i j hij
  cases j with
  | zero => omega
  | succ j => exact (h3 (h j) (h i) (hi.monotone (Nat.le_of_lt_succ hij))).trans (hcolor i)

theorem finite_choice {Q : Type} [Finite Q] {P : ℕ → Q → Prop}
    (h : often fun n => ∃ c, P n c) : ∃ c, often fun n => P n c := by
  classical
  by_contra hn
  unfold often at *
  push Not at hn
  choose bound hb using hn
  obtain ⟨M,hM⟩ := (Set.finite_range bound).bddAbove
  obtain ⟨n,hn,c,hc⟩ := h M
  exact hb c n ((hM (Set.mem_range_self c)).trans hn) hc

end Erdos332.Quota.Law

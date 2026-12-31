import QuotaBase

/-! Choose one slowly increasing test and one finite optimum per cubic block. -/
namespace Erdos332.Quota
open Finset
open scoped Classical
set_option autoImplicit false

theorem schedule {e L : ℕ → ℕ} {T : Set ℕ} (h : fits e L T) :
    ∃ r : ℕ → ℕ, Monotone r ∧ (∀ t, r t ≤ t) ∧ (∀ k, ∃ t, k ≤ r t) ∧
      ∀ t, ∀ n ≥ t^3, feasible e L T (r t) (r t) n := by
  let P (t k : ℕ) := ∀ n ≥ t^3, feasible e L T k k n
  let r (t : ℕ) := Nat.findGreatest (P t) t
  refine ⟨r,?_,fun t => Nat.findGreatest_le t,?_,?_⟩
  · intro s t hst
    exact Nat.findGreatest_mono (fun k h1 n hn =>
      h1 n (le_trans (Nat.pow_le_pow_left hst 3) hn)) hst
  · intro k
    by_cases hz : 0 < k
    · obtain ⟨N,hN⟩ := h k k hz
      refine ⟨k+N,Nat.le_findGreatest (by omega) (show P (k+N) k from ?_)⟩
      intro n hn
      have := Nat.le_self_pow (by decide : 3 ≠ 0) (k+N)
      exact hN n (by omega)
    exact ⟨0,by omega⟩
  · intro t
    have h0 : P t 0 := by
      intro n _
      exact ⟨∅,empty_subset _,by simp [free],by simp⟩
    exact Nat.findGreatest_spec (P := P t) (Nat.zero_le t) h0

def cell (r : ℕ → ℕ) (t : ℕ) : Finset ℕ := Ico (t^3 + r t) ((t+1)^3)

def optimum (e r : ℕ → ℕ) (T : Set ℕ) (b : ℕ → Finset ℕ) : Prop :=
  ∀ t, b t ⊆ cell r t ∧ free e T (r t) (b t) ∧
    ∀ I ⊆ cell r t, free e T (r t) I → I.card ≤ (b t).card

def marked (b : ℕ → Finset ℕ) : Set ℕ := {i | ∃ t, i ∈ b t}

theorem choose_marks (e r : ℕ → ℕ) (T : Set ℕ) :
    ∃ b, optimum e r T b := by
  exact Classical.axiomOfChoice (fun t => enough e T (r t) (cell r t))

variable {e r : ℕ → ℕ} {T : Set ℕ} {b : ℕ → Finset ℕ}

theorem single_cell (h : optimum e r T b) {i t : ℕ}
    (hi : i ∈ marked b) (lo : t^3 ≤ i) (up : i < (t+1)^3) : i ∈ b t := by
  obtain ⟨s,hs⟩ := hi
  obtain ⟨hl,hu⟩ := mem_Ico.mp ((h s).1 hs)
  have st : s = t := by
    rcases lt_trichotomy s t with h1|h1|h1
    · have := Nat.pow_le_pow_left (show s+1 ≤ t by omega) 3
      omega
    · exact h1
    have := Nat.pow_le_pow_left (show t+1 ≤ s by omega) 3
    omega
  exact st ▸ hs

theorem pullback (he : StrictMono e) (b : ℕ → Finset ℕ) :
    e ⁻¹' (e '' marked b) = marked b := by
  ext i
  exact ⟨by rintro ⟨j,hj,hji⟩; exact he.injective hji ▸ hj,fun hi => ⟨i,hi,rfl⟩⟩

theorem no_tail (h : optimum e r T b) (he : StrictMono e) (hp : positive T)
    (hr : Monotone r) (hu : ∀ k, ∃ t, k ≤ r t) :
    avoids (e '' marked b) T := by
  intro d hd hm
  obtain ⟨s,hs⟩ := hu d
  obtain ⟨x,y,⟨j,hj,rfl⟩,⟨i,hi,rfl⟩,hx,_,hdif⟩ :=
    (mem_iff _ _).mp hm (e (s^3))
  obtain ⟨t,hjt,htj⟩ := cube j
  have ht : s ≤ t := by
    by_contra hl
    have := Nat.pow_le_pow_left (show t+1 ≤ s by omega) 3
    have := he.le_iff_le.mp hx
    omega
  have hjb := single_cell h hj hjt htj
  have bound : d ≤ r t := le_trans hs (hr ht)
  have hjr := (mem_Ico.mp ((h t).1 hjb)).1
  have hij := he.le_iff_le.mp (show e i ≤ e j by omega)
  have hdis := he.add_le_nat (j-i) i
  rw [Nat.sub_add_cancel hij] at hdis
  have hib := single_cell h hi (show t^3 ≤ i by omega) (show i < (t+1)^3 by omega)
  have hd0 := hp d hd
  have h0 : i < j := by
    apply he.lt_iff_lt.mp
    omega
  exact (h t).2.1 i hib j hjb h0 (by omega) (by rwa [show e j - e i = d by omega])

end Erdos332.Quota

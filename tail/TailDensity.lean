import TailRows
import TailBands
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Data.Finset.Sort

namespace Erdos332.Quota.Law.Fixed.Inspection.Tail
set_option autoImplicit false

/-! A finite dyadic density bound for every depth. It applies to
any interval, including a prescribed prefix or a translated window. -/
open Finset
open scoped Classical

variable {A : Set ℕ} {R k L u n : ℕ}

theorem extract {P : ℕ → ℕ → Prop} (ht : k*L < n)
    (h : ∀ a < n, ∃ i < k, P a i) :
    ∃ i < k, ∃ f : ℕ → ℕ, (∀ a < L, f a < n ∧ P (f a) i) ∧
        ∀ a b, a < b → b < L → f a < f b := by
  have hex (a : ℕ) : ∃ i : ℕ, a < n → i < k ∧ P a i := by
    by_cases ha : a < n
    · obtain ⟨i,hi,hp⟩ := h a ha
      exact ⟨i,fun _ => ⟨hi,hp⟩⟩
    exact ⟨0,fun h => (ha h).elim⟩
  choose c hc using hex
  have hm : ∀ a ∈ range n, c a ∈ range k :=
    fun a ha => mem_range.mpr (hc a (mem_range.mp ha)).1
  obtain ⟨i,hi,hu⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to hm
    (show (range k).card*L < (range n).card by simpa using ht)
  let Y := (range n).filter (fun a => c a = i)
  let f (a : ℕ) := if ha : a < Y.card then Y.orderEmbOfFin rfl ⟨a,ha⟩ else 0
  have hv : L < Y.card := hu
  refine ⟨i,mem_range.mp hi,f,fun a ha => ?_,fun a b hab hb => ?_⟩
  · have hy : f a ∈ Y := by
      unfold f
      rw [dite_eq_left (by omega : a < Y.card)]
      exact Y.orderEmbOfFin_mem rfl _
    obtain ⟨ha',he⟩ := mem_filter.mp hy
    exact ⟨mem_range.mp ha',he ▸ (hc _ (mem_range.mp ha')).2⟩
  unfold f
  rw [dite_eq_left (by omega : a < Y.card),dite_eq_left (by omega : b < Y.card)]
  exact (Y.orderEmbOfFin rfl).strictMono (show (⟨a,by omega⟩ : Fin Y.card) < ⟨b,by omega⟩ from hab)

def localRule (p q R k : ℕ) (w : ℕ → ℕ) :=
  (∀ r, 0 < w r ∧ 2*w r ≤ priceAt r + 1) ∧
  ∀ s, valid k R s → ∀ X, chunk X p q R →
    ∃ i < k, rich X (s (i+1)) (w (s i))

variable {p q : ℕ} {w : ℕ → ℕ}

theorem by_blocks (rule : localRule p q R k w) {X : ℕ → Finset ℕ}
    (h : bands A (u+R) (u+L) p q R n X) (hn : k*(2*R) < n) :
    test (trim A (u+R)) (u+L) k R := by
  intro s hs
  obtain ⟨i,hi,f,hf,ho⟩ := extract
    (P := fun a i => rich (X a) (s (i+1)) (w (s i))) hn
    (fun a ha => rule.2 s hs _ (h.1 a ha).1)
  have he := (hs.2 i hi).2
  let Y := X ∘ f
  have hw : rowOf (trim A (u+R)) (u+L) R (2*s (i+1)) Y := by
    refine ⟨fun a ha => ?_,fun a b hab hb => ?_⟩
    · obtain ⟨hd,hx⟩ := h.1 _ (hf a (by omega)).1
      refine ⟨has_point hd,fun x hx' => ?_⟩
      obtain ⟨h1,h2,h3⟩ := hx x hx'
      exact ⟨by omega,h2,h1,h3⟩
    exact h.2 _ _ (ho a b hab (by omega)) (hf b (by omega)).1
  refine ⟨i,hi,assemble (w := w (s i)) (rule.1 _).1 (rule.1 _).2 he hw ?_⟩
  exact fun a ha => (hf a (by omega)).2

def budget (k p q R : ℕ) := (k*(2*R)+2) * cost p q R

def debit (q R : ℕ) := R + q + q*R
def fee (k R : ℕ) := (k*(2*R)+2) * debit (2^k) R

noncomputable def mass (A : Set ℕ) (u L : ℕ) :=
  ((Ico u (u+L)).filter (· ∈ A)).card

theorem weighted (rule : localRule p q R k w) (hl : R ≤ L)
    (h : p*L + budget k p q R < q * mass A u L) : test (trim A (u+R)) (u+L) k R := by
  have hs := hits_split A (show u ≤ u+L by omega)
  change hits A (u+L) = hits A u + mass A u L at hs
  have hm := Nat.mul_le_mul_left q (hits_loss A (Nat.le_add_right u R))
  rw [Nat.add_sub_cancel_left,Nat.mul_add] at hm
  let n := k*(2*R)+1
  have hf : budget k p q R = n*cost p q R + cost p q R := by
    exact Nat.succ_mul _ _
  rw [hf] at h
  have h0 : overflow A p q (p*R+n*cost p q R) (u+R) (u+L) := by
    unfold overflow
    rw [hs,Nat.mul_add]
    unfold cost at h ⊢
    linarith only [hm,h,Nat.zero_le (p*R),Nat.zero_le q]
  obtain ⟨X,hx⟩ := divide (by omega) h0
  exact by_blocks rule hx (Nat.lt_succ_self _)

theorem simple_rule : localRule 1 (2^k) R k span := by
  refine ⟨fun r => ?_,fun s hs X h => one_level hs ?_⟩
  · have := jump r
    unfold span
    omega
  simpa only [chunk,heavy,one_mul] using h

theorem finite_density (hl : R ≤ L)
    (h : L + fee k R < 2^k * mass A u L) : test (trim A (u+R)) (u+L) k R := by
  apply weighted simple_rule hl
  simpa only [fee,debit,budget,cost,one_mul] using h

theorem finite_prefix (A : Set ℕ) (k R : ℕ)
    (h : horizon R + fee k R < 2^k * hits A (horizon R)) : inspect A k R := by
  have he : mass A 0 (horizon R) = hits A (horizon R) := by
    simp [mass,hits]
  have hl := roomy R
  rw [← he] at h
  have := finite_density (by omega : R ≤ horizon R) h
  rw [zero_add,zero_add] at this
  exact this

end Erdos332.Quota.Law.Fixed.Inspection.Tail

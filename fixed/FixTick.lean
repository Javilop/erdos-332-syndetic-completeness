import LawDirect
import Mathlib.Computability.Halting

/-! Each halting machine releases a finite packet of earlier panels.
The test schedule sees no bit of the input. -/
namespace Erdos332.Quota.Law.Fixed
open Nat.Partrec (Code)
open Nat.Partrec.Code
open Denumerable
set_option autoImplicit false

def seen (e s : ℕ) : Bool := (evaln s (ofNat Code e) 0).isSome
def stops (e : ℕ) := (eval (ofNat Code e) 0).Dom
def ping (e s : ℕ) : Bool := seen e (s+1) && !(seen e s)

theorem seen_witness {e s : ℕ} : seen e s = true ↔ ∃ x, x ∈ evaln s (ofNat Code e) 0 := by
  unfold seen
  cases evaln s (ofNat Code e) 0 <;> simp

theorem seen_mono {e s t : ℕ} (h : s ≤ t) (hs : seen e s = true) : seen e t = true := by
  obtain ⟨x,hx⟩ := seen_witness.mp hs
  exact seen_witness.mpr ⟨x,evaln_mono h hx⟩

theorem seen_stop {e : ℕ} : stops e ↔ ∃ s, seen e s = true := by
  constructor
  · intro h
    obtain ⟨s,hs⟩ := evaln_complete.mp (Part.get_mem h)
    exact ⟨s,seen_witness.mpr ⟨_,hs⟩⟩
  rintro ⟨s,hs⟩
  obtain ⟨x,hx⟩ := seen_witness.mp hs
  exact (evaln_sound hx).choose

theorem ping_iff {e s : ℕ} :
    ping e s = true ↔ seen e (s+1) = true ∧ seen e s = false := by
  simp [ping]

theorem releasing {e : ℕ} (h : stops e) : ∃ s, ping e s = true := by
  have H := seen_stop.mp h
  have h1 := Nat.find_spec H
  generalize he : Nat.find H = n at h1
  cases n with
  | zero =>
    obtain ⟨_,hx⟩ := seen_witness.mp h1
    exact (Nat.not_lt_zero _ (evaln_bound hx)).elim
  | succ n =>
    refine ⟨n,ping_iff.mpr ⟨h1,?_⟩⟩
    exact Bool.eq_false_iff.mpr (Nat.find_min H (show n < Nat.find H by omega))

theorem ping_unique {e s t : ℕ} (h : ping e s = true) (g : ping e t = true) :
    s = t := by
  obtain ⟨hs,hf⟩ := ping_iff.mp h
  obtain ⟨ht,hg⟩ := ping_iff.mp g
  rcases lt_trichotomy s t with hl|hl|hl
  · have := seen_mono (show s+1 ≤ t by omega) hs
    simp [hg] at this
  · exact hl
  have := seen_mono (show t+1 ≤ s by omega) ht
  simp [hf] at this

end Erdos332.Quota.Law.Fixed

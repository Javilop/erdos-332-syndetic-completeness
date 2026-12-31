import SignalWindows
import SignalConverse

/-! Reconstruction of the three moments from two count energies and their integral. -/
namespace Erdos332.Signal

open Finset
set_option autoImplicit false

theorem ramp {d L : ℕ} (h : d ≤ L) :
    2*(∑ i ∈ range (L+1), (i-d)) + (2*L+1)*d = L*(L+1)+d^2 := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
  induction k with
  | zero =>
    have h0 : ∑ i ∈ range (d+0+1), (i-d) = 0 := by
      apply sum_eq_zero
      intro i hi
      have := mem_range.mp hi
      omega
    rw [h0]
    ring
  | succ k ih =>
    rw [sum_range_succ,show d+k.succ-d=k+1 by omega,← Nat.add_assoc d k 1]
    linarith only [ih (by omega)]

theorem tent_area {L : ℕ} {ds : List ℕ} (h : ∀ d ∈ ds, d ≤ L) :
    2*(∑ i ∈ range (L+1), tent i ds) + (2*L+1)*mass ds =
      L*(L+1)*ds.length + energy ds := by
  induction ds with
  | nil => simp [tent,mass,energy]
  | cons d ds ih =>
    have h1 := ramp (h d (by simp))
    have h2 := ih (fun x hx => h x (by simp [hx]))
    have he (i : ℕ) : tent i (d::ds) = (i-d) + tent i ds := by simp [tent]
    simp_rw [he]
    rw [sum_add_distrib,List.length_cons]
    have hm : mass (d::ds) = d+mass ds := by simp [mass]
    have hs : energy (d::ds) = d^2+energy ds := by simp [energy]
    rw [hm,hs]
    linarith only [h1,h2]

theorem tent_height {L : ℕ} {ds : List ℕ} (h : ∀ d ∈ ds, d ≤ L) :
    tent L ds + mass ds = L*ds.length := by
  induction ds with
  | nil => simp [tent,mass]
  | cons d ds ih =>
    have h1 := Nat.sub_add_cancel (h d (by simp))
    have h2 := ih (fun x hx => h x (by simp [hx]))
    unfold mass tent at *
    simp only [List.map_cons,List.sum_cons,List.length_cons]
    linarith only [h1,h2]

def rise (xs : List ℕ) := census xs (xs.length+1) - census xs xs.length

def area (xs : List ℕ) := ∑ h ∈ range (xs.length+1), census xs h

theorem first_two {xs : List ℕ} (hs : xs.Pairwise (· < ·)) :
    let L := xs.length
    let ds := scan L xs
    rise xs = L + 2*ds.length ∧ census xs L + 2*mass ds = L*rise xs := by
  let L := xs.length
  let ds := scan L xs
  have hh (h : ℕ) (hl : L ≤ h) (hu : h ≤ L+1) :
      census xs h + 2*mass ds = h*(L + 2*ds.length) := by
    rw [census_eq hs hu]
    have he : tent h ds + mass ds = h * ds.length :=
      tent_height fun d hd => (scan_cap L xs d hd).trans hl
    change h*L + 2*tent h ds + 2*mass ds = _
    linarith
  have h1 := hh L le_rfl (by omega)
  have h2 := hh (L+1) (by omega) le_rfl
  have he : rise xs = L + 2*ds.length := by
    have hg : census xs (L+1) = census xs L + (L+2*ds.length) := by linarith only [h1,h2]
    change census xs (L+1) - census xs L = _
    rw [hg,Nat.add_sub_cancel_left]
  exact ⟨he,by change census xs L + 2*mass ds = L*rise xs; rwa [he]⟩

theorem third {xs : List ℕ} (hs : xs.Pairwise (· < ·)) :
    let L := xs.length
    2*area xs + L^2*rise xs =
      (2*L+1)*census xs L + 2*energy (scan L xs) := by
  let L := xs.length
  let ds := scan L xs
  have ha : area xs = (∑ i ∈ range (L+1), i)*L + 2*(∑ i ∈ range (L+1), tent i ds) := by
    rw [sum_mul,mul_sum,← sum_add_distrib]
    apply sum_congr rfl
    intro i hi
    exact census_eq hs (mem_range.mp hi).le
  have h0 : 2*(∑ i ∈ range (L+1), i) = L*(L+1) := by simpa using ramp (d:=0) (L:=L) (by omega)
  have ht : 2*(∑ i ∈ range (L+1), tent i ds) + (2*L+1)*mass ds =
      L*(L+1)*ds.length + energy ds := tent_area (scan_cap L xs)
  have hh : rise xs = L+2*ds.length ∧ census xs L + 2*mass ds = L*rise xs := first_two hs
  have hb := congrArg (fun x : ℕ => x*L) h0
  have hc := congrArg (fun x : ℕ => x*(2*L+1)) hh.2
  have hd := congrArg (fun x : ℕ => x*L*(L+1)) hh.1
  change 2*area xs + L^2*rise xs = (2*L+1)*census xs L + 2*energy ds
  linarith only [ha,hb,hc,hd,ht]

end Erdos332.Signal

import SignalScan

/-! No late-sample hypothesis. A growing test forces linearly many
observations inside the target scale, even when old elements are retained. -/
namespace Erdos332.Signal

set_option autoImplicit false

def near (b M : ℕ) (ds : List ℕ) : ℕ :=
  (ds.filter fun d => decide (b < d ∧ d ≤ b+M)).length

theorem outside {d b M j : ℕ} (hj : j = 2*b + M + 1) (h : ¬ (b < d ∧ d ≤ b+M)) :
    4*j*d + (M+1)^2 ≤ 4*d^2 + j^2 := by
  subst j
  rcases le_or_gt d b with hd|hd
  · obtain ⟨t,ht⟩ := Nat.exists_eq_add_of_le hd
    rw [ht]
    nlinarith
  · have hh : b+M+1 ≤ d := by omega
    obtain ⟨t,ht⟩ := Nat.exists_eq_add_of_le hh
    rw [ht]
    nlinarith

theorem lower_sum {b M j : ℕ} (hj : j = 2*b+M+1) (ds : List ℕ) :
    4*j*mass ds + (M+1)^2 * ds.length ≤
      4*energy ds + j^2 * ds.length + (M+1)^2 * near b M ds := by
  induction ds with
  | nil => simp [near,mass,energy]
  | cons d ds ih =>
    unfold near energy mass at *
    by_cases h : b < d ∧ d ≤ b+M
    · simp only [List.sum_cons,List.map_cons,List.length_cons,List.filter_cons,
        decide_eq_true h,↓reduceIte]
      rcases Nat.le_total j (2*d) with ht|ht
      · obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le ht
        have hsq : 4*j*d ≤ 4*d^2+j^2 := by nlinarith [congrArg (fun x : ℕ => x^2) hk]
        linarith
      · obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le ht
        have hsq : 4*j*d ≤ 4*d^2+j^2 := by rw [hk]; nlinarith
        linarith
    · simp only [List.sum_cons,List.map_cons,List.length_cons,List.filter_cons,
        decide_eq_false h,Bool.false_eq_true,↓reduceIte]
      linarith [outside hj h]

theorem many_pairs {b M j : ℕ} (hj : j = 2*b+M+1) {xs : List ℕ} (hp : passes M j xs) :
    (2*M+1)*xs.length ≤ 2*(M+1)^2 * near b M (scan xs.length xs) := by
  let L := xs.length
  let ds := scan L xs
  have hh : 2*ds.length ≤ L ∧ 4*mass ds = j*L ∧ 8*energy ds ≤ (j^2+M^2)*L := hp
  obtain ⟨hl,hm,he⟩ := hh
  have ha := lower_sum hj ds
  have hb : (M+1)^2 ≤ j^2 := Nat.pow_le_pow_left (by omega) 2
  obtain ⟨r,hr⟩ := Nat.exists_eq_add_of_le hl
  have hd := Nat.mul_le_mul_right r hb
  have hi := congrArg (fun x : ℕ => j*x) hm
  change (2*M+1)*L ≤ 2*(M+1)^2 * near b M ds
  rw [hr] at he hi ⊢
  linarith only [ha,hd,hi,he]

theorem near_cap {xs : List ℕ} (hs : xs.Nodup) (b M : ℕ) : near b M xs ≤ b+M+1 := by
  let ds := xs.filter fun d => decide (b < d ∧ d ≤ b+M)
  have hn : ds.Nodup := hs.filter _
  have sub : ds.toFinset ⊆ Finset.range (b+M+1) := by
    intro x hx
    have := of_decide_eq_true (List.mem_filter.mp (List.mem_toFinset.mp hx)).2
    exact Finset.mem_range.mpr (by omega)
  have hh := Finset.card_le_card sub
  rw [List.toFinset_card_of_nodup hn,Finset.card_range] at hh
  exact hh

end Erdos332.Signal

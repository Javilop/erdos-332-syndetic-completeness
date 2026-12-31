import SignalBlocks

/-! Exact mean and variance in integer arithmetic. -/
namespace Erdos332.Signal

set_option autoImplicit false

theorem ignore_zero (ds : List ℕ) :
    mass (ds.filter (· != 0)) = mass ds ∧ energy (ds.filter (· != 0)) = energy ds := by
  induction ds with
  | nil => simp
  | cons d ds ih =>
    unfold mass energy at *
    by_cases hd : d = 0 <;> simp [hd,ih.1,ih.2]

theorem variance_bound {M W V : ℕ} (hc : W+V ≤ 2*M) :
    W*V ≤ M^2 ∧ ((W ≠ M ∨ V ≠ M) → W*V+1 ≤ M^2) := by
  have hh := Nat.pow_le_pow_left hc 2
  have sq : 4*(W*V) ≤ (W+V)^2 := by
    rcases Nat.le_total W V with h|h
    · obtain ⟨t,ht⟩ := Nat.exists_eq_add_of_le h
      rw [ht]
      nlinarith
    · obtain ⟨t,ht⟩ := Nat.exists_eq_add_of_le h
      rw [ht]
      nlinarith
  constructor
  · linarith
  intro hn
  by_cases ht : W+V < 2*M
  · have hn' := Nat.pow_lt_pow_left ht (by decide : 2 ≠ 0)
    linarith
  have hn' : W ≠ V := by omega
  have hsq : 4*(W*V) < (W+V)^2 := by
    rcases lt_or_gt_of_ne hn' with h|h
    · obtain ⟨t,ht'⟩ := Nat.exists_eq_add_of_le (show W+1 ≤ V by omega)
      rw [ht']
      nlinarith
    · obtain ⟨t,ht'⟩ := Nat.exists_eq_add_of_le (show V+1 ≤ W by omega)
      rw [ht']
      nlinarith
  linarith

theorem mix_numbers {j u v W V : ℕ} (a : 2*u + V = j) (b : 2*v = j + W)
    (k : ℕ) :
    4*(k*W*u+k*V*v) = j*(2*(k*W+k*V)) ∧
    8*(k*W*u^2+k*V*v^2) = (j^2+W*V)*(2*(k*W+k*V)) := by
  constructor
  · calc
      _ = 2*k*(W*(2*u)+V*(2*v)) := by ring
      _ = _ := by rw [b,← a]; ring
  · calc
      _ = 2*k*(W*(2*u)^2+V*(2*v)^2) := by ring
      _ = (j^2+W*V)*(2*(k*W+k*V)) := by rw [b,← a]; ring

theorem mixture {A : Set ℕ} {u v j : ℕ} (hu : (u:ℤ) ∈ D_A A) (hv : (v:ℤ) ∈ D_A A)
    (ha : 2*u ≤ j) (hb' : j < 2*v) (N : ℕ) :
    ∃ xs : List ℕ, xs.Pairwise (· < ·) ∧ (∀ x ∈ xs, x ∈ A) ∧ N < xs.length ∧
      let L := xs.length
      let ts := scan L xs
      2*ts.length ≤ L ∧ 4*mass ts = j*L ∧
        8*energy ts = (j^2 + (2*v-j)*(j-2*u))*L := by
  let W := 2*v-j
  let V := j-2*u
  let k := N+v+1
  let ds := List.replicate (k*W) u ++ List.replicate (k*V) v
  let L := 2*ds.length
  have hL : L = 2*(k*W+k*V) := by simp [L,ds]
  have hw : 1 ≤ W := by unfold W; omega
  have hg : k ≤ k*W := by simpa using Nat.mul_le_mul_left k hw
  have ht : N+v < L := by unfold k at *; omega
  have hg' (d : ℕ) (hd : d ∈ ds) : (d:ℤ) ∈ D_A A ∧ d ≤ L := by
    rcases List.mem_append.mp hd with h|h
    · have he := (List.mem_replicate.mp h).2
      exact ⟨by rwa [he],by omega⟩
    · have he := (List.mem_replicate.mp h).2
      exact ⟨by rwa [he],by omega⟩
  obtain ⟨xs,hs,hm,hl,hr⟩ := assemble ds hg' 0
  change xs.length = L at hl
  refine ⟨xs,hs,fun x hx => (hm x hx).1,by omega,?_⟩
  rw [hl]
  dsimp only
  rw [hr,(ignore_zero ds).1,(ignore_zero ds).2]
  refine ⟨Nat.mul_le_mul_left 2 (List.length_filter_le _ ds),?_⟩
  rw [hL]
  have he := mix_numbers (u:=u) (v:=v) (V:=V) (W:=W) (j:=j)
    (by unfold V; omega) (by unfold W; omega) k
  simpa [mass,energy,ds,List.sum_replicate] using he

theorem sample_of_width {A : Set ℕ} {M : ℕ} (hb : width A M) : admits A M := by
  intro j N
  obtain ⟨u,v,hu,hv,ha,hb',hc⟩ := bracket hb j
  obtain ⟨xs,hs,hm,hl,hr,hj,he⟩ := mixture hu hv ha hb' N
  have hp := (variance_bound (M:=M) (W:=2*v-j) (V:=j-2*u) (by omega)).1
  exact ⟨xs,hs,hm,hl,hr,hj,he.le.trans (Nat.mul_le_mul_right _ (Nat.add_le_add_left hp _))⟩

end Erdos332.Signal

import SignalScan

/-! Any rational mixture of recurring positive tones and zero can be realized
by an unweighted sample, with all unintended interactions beyond its cutoff. -/
namespace Erdos332.Signal

set_option autoImplicit false

theorem zero_mem {A : Set ℕ} {M : ℕ} (h : width A M) : (0:ℤ) ∈ D_A A := by
  obtain ⟨d,hd,_⟩ := h 0
  refine (mem_iff A 0).mpr fun N => ?_
  obtain ⟨x,_,hx,_,hh,_⟩ := (mem_iff A d).mp hd N
  exact ⟨x,x,hx,hx,hh,hh,by omega⟩

theorem slot {A : Set ℕ} {d L : ℕ} (hd : (d:ℤ) ∈ D_A A) (hl : d ≤ L) (N : ℕ) :
    ∃ x y : ℕ, x ∈ A ∧ y ∈ A ∧ N ≤ x ∧ x < y ∧
        (if y-x ≤ L then [y-x] else []) = [d].filter (· != 0) := by
  obtain ⟨y,x,hy,hx,_,hn,he⟩ := (mem_iff A d).mp hd N
  by_cases hz : d = 0
  · obtain ⟨t,_,ht,_,ht',_⟩ := (mem_iff A d).mp hd (x+L+1)
    exact ⟨x,t,hx,ht,hn,by omega,by simp [hz,show ¬ t-x ≤ L by omega]⟩
  · exact ⟨x,y,hx,hy,hn,by omega,by simp [show y-x=d by omega,hl,hz]⟩

theorem assemble {A : Set ℕ} {L : ℕ} (ds : List ℕ)
    (h : ∀ d ∈ ds, (d:ℤ) ∈ D_A A ∧ d ≤ L) (N : ℕ) :
    ∃ xs : List ℕ, xs.Pairwise (· < ·) ∧ (∀ x ∈ xs, x ∈ A ∧ N ≤ x) ∧
      xs.length = 2*ds.length ∧ scan L xs = ds.filter (· != 0) := by
  induction ds generalizing N with
  | nil => exact ⟨[],by simp [scan]⟩
  | cons d ds ih =>
    obtain ⟨hd,hl⟩ := h d (by simp)
    obtain ⟨x,y,hx,hy,hn,hxy,hrow⟩ := slot hd hl N
    obtain ⟨ys,hs,hm,hsize,hscan⟩ := ih (fun t ht => h t (by simp [ht])) (y+L+1)
    have far (t : ℕ) (ht : t ∈ ys) : y+L < t := (hm t ht).2
    have far' (t : ℕ) (ht : t ∈ ys) : x+L < t := by have := far t ht; omega
    refine ⟨x::y::ys,?_,?_,?_,?_⟩
    · refine List.pairwise_cons.mpr ⟨?_,List.pairwise_cons.mpr ⟨?_,hs⟩⟩
      · intro t ht
        rcases List.mem_cons.mp ht with rfl|ht
        · exact hxy
        have := far t ht
        omega
      · intro t ht
        have := far t ht
        omega
    · intro t ht
      rcases List.mem_cons.mp ht with rfl|ht
      · exact ⟨hx,hn⟩
      rcases List.mem_cons.mp ht with rfl|ht
      · exact ⟨hy,by omega⟩
      exact ⟨(hm t ht).1,by have := far t ht; omega⟩
    · simp only [List.length_cons]; omega
    · rw [scan,scan,row,row_nil far',row_nil far,hscan]
      rw [hrow,List.nil_append,← List.filter_append]
      rfl

theorem bracket {A : Set ℕ} {M : ℕ} (hb : width A M) (j : ℕ) :
    ∃ u v : ℕ, (u:ℤ) ∈ D_A A ∧ (v:ℤ) ∈ D_A A ∧
      2*u ≤ j ∧ j < 2*v ∧ v ≤ u+M := by
  classical
  let P (n : ℕ) := (n:ℤ) ∈ D_A A
  have hp : P 0 := by simpa [P] using zero_mem hb
  let u := Nat.findGreatest P (j/2)
  have hu : P u := Nat.findGreatest_spec (Nat.zero_le _) hp
  have hj : u ≤ j/2 := Nat.findGreatest_le _
  obtain ⟨s,hs,h1,h2⟩ := hb ((u:ℤ)+1)
  have hv : P s.toNat := by unfold P; rwa [show (s.toNat:ℤ) = s by omega]
  have h3 : j/2 < s.toNat := by
    by_contra! h
    have : s.toNat ≤ u := Nat.le_findGreatest h hv
    omega
  exact ⟨u,s.toNat,hu,hv,by omega,by omega,by omega⟩

end Erdos332.Signal

import SelectScan

/-! A pair probe with a two-site fallback. Input beyond the specified
length is never queried by the finite approximants. -/
namespace Erdos332.Quota.Select
set_option autoImplicit false

def site (a : ℕ → Bool) (n u : ℕ) : ℕ :=
  (scan (fun i => decide (u ≤ i) && a i) n).getD u

def probe (a : ℕ → Bool) (n d u : ℕ) : ℕ × ℕ :=
  match scan (fun i => decide (u ≤ i) && a i && a (i+d)) (n-d) with
  | some i => (i,i+d)
  | none => let x := site a n u; (x,site a n (x+1))

noncomputable def nextSite (A : Set ℕ) (u : ℕ) : ℕ :=
  (first fun i => u ≤ i ∧ i ∈ A).getD u

noncomputable def slot (A : Set ℕ) (d u : ℕ) : ℕ × ℕ :=
  match first (fun i => (u ≤ i ∧ i ∈ A) ∧ i+d ∈ A) with
  | some i => (i,i+d)
  | none => let x := nextSite A u; (x,nextSite A (x+1))

def reads (a : ℕ → Bool) (A : Set ℕ) : Prop := ∀ i, a i = true ↔ i ∈ A

variable {a c : ℕ → Bool} {A : Set ℕ} {n d : ℕ}

theorem site_local (h : ∀ i < n, a i = c i) (u : ℕ) : site a n u = site c n u := by
  unfold site
  rw [scan_local (p := fun i => decide (u ≤ i) && a i)
    (q := fun i => decide (u ≤ i) && c i) n (fun i hi => by rw [h i hi])]

theorem probe_local (h : ∀ i < n, a i = c i) (d u : ℕ) :
    probe a n d u = probe c n d u := by
  have he := scan_local (p := fun i => decide (u ≤ i) && a i && a (i+d))
    (q := fun i => decide (u ≤ i) && c i && c (i+d))
    (n-d) (fun i hi => by rw [h i (by omega), h (i+d) (by omega)])
  unfold probe
  simp only [he, site_local h]

theorem site_limit (ha : reads a A) (u : ℕ) :
    ∃ k, ∀ n ≥ k, site a n u = nextSite A u := by
  obtain ⟨k,hk⟩ := eventually_first (fun i => decide (u ≤ i) && a i)
    (fun i => u ≤ i ∧ i ∈ A) (by simp [ha _])
  refine ⟨k,fun n h => ?_⟩
  unfold site nextSite
  rw [hk n h]

theorem probe_limit (ha : reads a A) (d u : ℕ) :
    ∃ k, ∀ n ≥ k, probe a n d u = slot A d u := by
  obtain ⟨k,hk⟩ := eventually_first (fun i => decide (u ≤ i) && a i && a (i+d))
    (fun i => (u ≤ i ∧ i ∈ A) ∧ i+d ∈ A) (by simp [ha _])
  obtain ⟨l,hl⟩ := site_limit ha u
  obtain ⟨r,hr⟩ := site_limit ha (nextSite A u + 1)
  refine ⟨k+d+l+r,fun n hn => ?_⟩
  unfold probe slot
  simp only [hk (n-d) (by omega), hl n (by omega), hr n (by omega)]

theorem next_bound (A : Set ℕ) (u : ℕ) : u ≤ nextSite A u := by
  unfold nextSite
  cases h : first (fun i => u ≤ i ∧ i ∈ A) with
  | none => exact le_rfl
  | some i => exact (first_some h).1.1

theorem next_mem (ha : A.Infinite) (u : ℕ) : nextSite A u ∈ A := by
  unfold nextSite
  cases h : first (fun i => u ≤ i ∧ i ∈ A) with
  | some i => exact (first_some h).1.2
  | none =>
    obtain ⟨x,hx,hx'⟩ := ha.exists_notMem_finite (Set.finite_Iic u)
    exact (first_none h x ⟨le_of_not_ge hx',hx⟩).elim

theorem slot_order (A : Set ℕ) (hd : 0 < d) (u : ℕ) :
    u ≤ (slot A d u).1 ∧ (slot A d u).1 < (slot A d u).2 := by
  unfold slot
  split
  next i hi => exact ⟨(first_some hi).1.1.1, Nat.lt_add_of_pos_right hd⟩
  exact ⟨next_bound A u, next_bound A (nextSite A u + 1)⟩

theorem slot_mem (ha : A.Infinite) (d u : ℕ) :
    (slot A d u).1 ∈ A ∧ (slot A d u).2 ∈ A := by
  unfold slot
  split
  next i hi => exact ⟨(first_some hi).1.1.2, (first_some hi).1.2⟩
  exact ⟨next_mem ha u,next_mem ha (nextSite A u + 1)⟩

theorem slot_gap (hd : (d : ℤ) ∈ D_A A) (u : ℕ) :
    (slot A d u).2 - (slot A d u).1 = d := by
  unfold slot
  split
  next i _ => exact Nat.add_sub_cancel_left i d
  next h =>
    obtain ⟨x,y,hx,hy,_,huy,hxy⟩ := (mem_iff _ _).mp hd u
    exact (first_none h y ⟨⟨huy,hy⟩,by rwa [← show x = y+d by omega]⟩).elim

end Erdos332.Quota.Select

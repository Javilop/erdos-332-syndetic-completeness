import EraseClock

/-! Concatenate the selected blocks above an arbitrary growth floor. -/
namespace Erdos332.Quota.Erase
open Finset
open scoped Classical
set_option autoImplicit false

def floorAt (g : ℕ → ℕ) (t : ℕ) := (range (prior (t+1))).sup g

noncomputable def gate (g : ℕ → ℕ) (A : Set ℕ) : ℕ → ℕ
  | 0 => floorAt g 0
  | t+1 => (batch A t (gate g A t)).sup id + (t+1)*(t+1) + 1 + floorAt g (t+1)

noncomputable def block (g : ℕ → ℕ) (A : Set ℕ) (t : ℕ) := batch A t (gate g A t)

noncomputable def lookup (X : Finset ℕ) (i : ℕ) :=
  if h : i < X.card then X.orderEmbOfFin rfl ⟨i,h⟩ else 0

noncomputable def sample (g : ℕ → ℕ) (A : Set ℕ) (i : ℕ) :=
  lookup (block g A (clock i)) (i-prior (clock i))

variable {A : Set ℕ} {g : ℕ → ℕ} {t s i j : ℕ} {X : Finset ℕ}

theorem gate_limit (ha : cofinal A) (g : ℕ → ℕ) (t : ℕ) :
    ∃ N, ∀ n ≥ N, gate g (initial A n) t = gate g A t := by
  induction t with
  | zero => exact ⟨0,fun _ _ => rfl⟩
  | succ t ih =>
    obtain ⟨u,hu⟩ := ih
    obtain ⟨v,hv⟩ := batch_limit ha t (gate g A t)
    refine ⟨u+v,fun n h => ?_⟩
    simp only [gate]
    rw [hu n (by omega),hv n (by omega)]

theorem sample_limit (ha : cofinal A) (g : ℕ → ℕ) (i : ℕ) :
    ∃ N, ∀ n ≥ N, sample g (initial A n) i = sample g A i := by
  obtain ⟨u,hu⟩ := gate_limit ha g (clock i)
  obtain ⟨v,hv⟩ := batch_limit ha (clock i) (gate g A (clock i))
  refine ⟨u+v,fun n h => ?_⟩
  unfold sample block
  rw [hu n (by omega),hv n (by omega)]

theorem block_spec (ha : cofinal A) (g : ℕ → ℕ) (t : ℕ) :
    eligible A (gate g A t) (t+1) (lengthAt t) (block g A t) := batch_spec ha

theorem gate_mono (ha : cofinal A) (g : ℕ → ℕ) : StrictMono (gate g A) := by
  apply strictMono_nat_of_lt_succ
  intro t
  obtain ⟨hl,he,_⟩ := block_spec ha g t
  obtain ⟨x,hx⟩ := card_pos.mp (he.symm ▸ length_pos t : 0 < (block g A t).card)
  have := (hl x hx).2
  have hh : x ≤ (block g A t).sup id := le_sup (f := id) hx
  change gate g A t < (block g A t).sup id + (t+1)*(t+1) + 1 + floorAt g (t+1)
  omega

theorem separated (ha : cofinal A) (g : ℕ → ℕ) (h : s < t) :
    apart (s+1) (block g A s) (block g A t) := by
  intro x hx y hy
  have hh : x ≤ (block g A s).sup id := le_sup (f := id) hx
  have hl := le_trans ((gate_mono ha g).monotone (show s+1 ≤ t from h))
    (((block_spec ha g t).1 y hy).2)
  change (block g A s).sup id + (s+1)*(s+1) + 1 + floorAt g (s+1) ≤ y at hl
  omega

theorem lookup_mem (h : i < X.card) : lookup X i ∈ X := by
  rw [lookup,dite_eq_left h]
  exact orderEmbOfFin_mem X rfl _

theorem lookup_lt (h : i < j) (hj : j < X.card) : lookup X i < lookup X j := by
  have hi := lt_trans h hj
  rw [lookup,dite_eq_left hi,lookup,dite_eq_left hj]
  exact (X.orderEmbOfFin rfl).strictMono (show (⟨i,hi⟩ : Fin X.card) < ⟨j,hj⟩ from h)

theorem index_bound (ha : cofinal A) (g : ℕ → ℕ) (i : ℕ) :
    i-prior (clock i) < (block g A (clock i)).card := by
  obtain ⟨h1,h2⟩ := clock_bounds i
  rw [prior_succ] at h2
  rw [(block_spec ha g _).2.1]
  omega

theorem inside_block (ha : cofinal A) (g : ℕ → ℕ) (i : ℕ) :
    sample g A i ∈ block g A (clock i) := lookup_mem (index_bound ha g i)

theorem sample_inside (ha : cofinal A) (g : ℕ → ℕ) : Set.range (sample g A) ⊆ A := by
  rintro _ ⟨i,rfl⟩
  exact ((block_spec ha g _).1 _ (inside_block ha g i)).1

theorem sample_mono (ha : cofinal A) (g : ℕ → ℕ) : StrictMono (sample g A) := by
  intro i j h
  obtain ⟨h1,h2⟩ := clock_bounds i
  obtain ⟨h3,h4⟩ := clock_bounds j
  have h5 := prior_strict.lt_iff_lt.mp (lt_trans (lt_of_le_of_lt h1 h) h4)
  by_cases he : clock i = clock j
  · have hb := index_bound ha g j
    unfold sample
    rw [he] at h1 ⊢
    exact lookup_lt (by omega) hb
  have := separated ha g (show clock i < clock j by omega)
    _ (inside_block ha g i) _ (inside_block ha g j)
  omega

theorem sample_floor (ha : cofinal A) (g : ℕ → ℕ) (i : ℕ) : g i ≤ sample g A i := by
  have h1 : g i ≤ floorAt g (clock i) := le_sup (f := g) (mem_range.mpr (clock_bounds i).2)
  have h2 : floorAt g (clock i) ≤ gate g A (clock i) := by
    cases clock i with
    | zero => exact le_rfl
    | succ t => rw [gate]; omega
  exact le_trans (le_trans h1 h2) (((block_spec ha g _).1 _ (inside_block ha g i)).2)

end Erdos332.Quota.Erase

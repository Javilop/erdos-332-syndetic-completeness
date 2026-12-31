import FixCover

/-! The exact force of an escape modulus is already visible at
one location in the zero-slack placements. -/
namespace Erdos332.Quota.Law.Fixed
set_option autoImplicit false

def escapes (f : ℕ → ℕ) := ∀ t n, f t ≤ n → ∀ i ∈ (row n).flatten, t < i

theorem eventually_escapes (t : ℕ) : ∃ N, ∀ n ≥ N, ∀ i ∈ (row n).flatten, t < i := by
  obtain ⟨N,hN⟩ := later t
  exact ⟨N,fun n hn i hi => (hN n hn).trans_le ((bank_shape _ _).1.1 i hi)⟩

theorem first_probe (e : ℕ) : e+1 ∈ (bank (e+1) 0).flatten := by
  have hh : left 0 = 0 := (digits 0 0).1
  unfold bank
  generalize he : List.range (e+1) = l
  cases l with
  | nil => have := congrArg List.length he; simp at this
  | cons j l =>
    rw [pack,List.flatten_cons,cell,block]
    simp [hh,sites]

theorem decodes {f : ℕ → ℕ} (h : escapes f) (e : ℕ) :
    stops e ↔ seen e (f (e+1)) = true := by
  refine ⟨?_,fun h => seen_stop.mpr ⟨_,h⟩⟩
  intro he
  obtain ⟨s,hs⟩ := releasing he
  have hm := (load (Nat.lt_succ_self e) hs (Nat.zero_le s)).2
  have hl : s ≤ serial (e+1) e s 0 :=
    (Nat.left_le_pair s 0).trans (Nat.right_le_pair _ _)
  have hn : serial (e+1) e s 0 < f (e+1) :=
    lt_of_not_ge fun hg => (lt_irrefl _) (h _ _ hg _ (hm.symm ▸ first_probe e))
  exact seen_mono (by omega : s+1 ≤ f (e+1)) (ping_iff.mp hs).1

theorem non_effective {f : ℕ → ℕ} (h : escapes f) : ¬Computable f :=
  fun hc => notime (hc.comp Primrec.succ.to_comp) (decodes h)

end Erdos332.Quota.Law.Fixed

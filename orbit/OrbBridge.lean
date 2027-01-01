import OrbExample
namespace Erdos332.Orbit
open scoped Classical
set_option autoImplicit false

/-- Retyped directly in terms of finite rows and membership in the input.
    Here h is still one less than word length. -/
def rowTest (A : Set ℕ) (h m : ℕ) :=
  ∃ p : ℕ, ∃ hp : 0 < p, p ≤ 2^25 * (2^(h+1))^20 ∧ ∃ b : Fin p → Bool,
    (∀ j : Fin p, ∃ i : Fin p, ∃ t : Fin m,
      b i = true ∧ b ⟨(i.val+j.val+t.val)%p,Nat.mod_lt _ hp⟩ = true) ∧
    ∀ j : Fin p, ∃ n : ℕ, ∀ k : Fin (h+1),
      (b ⟨(j.val+k.val)%p,Nat.mod_lt _ hp⟩ = true ↔ n+k.val ∈ A)

theorem rows (A : Set ℕ) (h m : ℕ) : rowTest A h m ↔ test (bit A) h m := by
  constructor
  · rintro ⟨p,hp,hq,b,hx,ht⟩
    choose n hn using ht
    let f (i : Fin p) := n i+1
    refine ⟨Finset.univ.sup f,p,hp,by rwa [limit_formula],b,hx,?_⟩
    intro i
    refine ⟨⟨n i,Finset.le_sup (f:=f) (Finset.mem_univ i)⟩,?_⟩
    funext j
    exact Bool.eq_iff_iff.mpr ((hn i j).trans bit_true.symm)
  rintro ⟨_,p,hp,hq,b,hx,ht⟩
  rw [limit_formula] at hq
  refine ⟨p,hp,hq,b,hx,?_⟩
  intro i
  obtain ⟨n,hn⟩ := ht i
  exact ⟨n.val,fun j => (Bool.eq_iff_iff.mp (congrFun hn j)).trans bit_true⟩

theorem paper (A : Set ℕ) (m : ℕ) :
    (∀ h : ℕ, rowTest A h m) ↔
    ∀ z : ℤ, ∃ d : ℤ, Set.Infinite { (a,b) : ℕ × ℕ |
      a ∈ A ∧ b ∈ A ∧ (a : ℤ) - (b : ℤ) = d } ∧ z ≤ d ∧ d < z + (m : ℤ) :=
  (forall_congr' fun h => rows A h m).trans (sharp A m)

/-- The optimization is over *all* tapes subject to local restrictions.
    Restriction to periodic candidates and the period cap are both free. -/
theorem extremal (a : Tape) (h m : ℕ) :
    test a h m ↔ ∃ B : Set ℕ, legal a (bit B) h ∧ width B m := by
  constructor
  · intro ht
    obtain ⟨p,hp,u,hu,hl,hc⟩ := remove_cap.mp ht
    refine ⟨{i : ℕ | u i = true},?_,periodic_width hp hu hc⟩
    have e : bit {i : ℕ | u i = true} = u := by funext j; simp [bit]
    rwa [e]
  rintro ⟨B,hB,hw⟩
  obtain ⟨p,hp,hq,u,hu,hl,hc⟩ := feasible.of_width hw h
  exact test_iff.mpr ⟨p,hp,hq,u,hu,hB.trans hl,hc⟩

/-- Inclusion of ordinary factors transfers every width. -/
theorem factor_transfer (A B : Set ℕ) (hl : ∀ h, legal (bit A) (bit B) h)
    (m : ℕ) (hw : width B m) : width A m :=
  (sharp A m).mp (fun h => (extremal _ _ _).mpr ⟨B,hl h,hw⟩)

end Erdos332.Orbit

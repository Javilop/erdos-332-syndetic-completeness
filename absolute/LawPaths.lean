import LawRamsey

/-! A clocked machine may allow several outputs for the same pair of
states. At a fixed level only existence of a successful output matters.
All states used at a checkpoint are understood to be reachable. -/
namespace Erdos332.Quota.Law
set_option autoImplicit false

structure Machine (Q : Type) where
  edge : ℕ → Q → Q → Prop
  flag : Q → Q → Rule
  up : ∀ x y, upward (flag x y)
  loc : ∀ x y, localRule (flag x y)

variable {Q : Type}
def travels (M : Machine Q) (f : ℕ → Q) (a b : ℕ) : Prop :=
  ∀ n, a ≤ n → n < b → M.edge n (f n) (f (n+1))

def link (M : Machine Q) (a b : ℕ) (x y : Q) : Prop :=
  ∃ f, travels M f a b ∧ f a = x ∧ f b = y

def visit (M : Machine Q) (p : ℕ) (A : Set ℕ) (f : ℕ → Q) (n : ℕ) :=
  M.flag (f n) (f (n+1)) p n A

def accepts (M : Machine Q) (p : ℕ) (A : Set ℕ) : Prop :=
  ∃ (f : ℕ → Q) (a : ℕ), (∀ n ≥ a, M.edge n (f n) (f (n+1))) ∧ often (visit M p A f)

def piece (t : ℕ → ℕ) (n : ℕ) :=
  Nat.findGreatest (fun i => t i ≤ n) n

theorem piece_known {t : ℕ → ℕ} (ht : StrictMono t) {i n : ℕ}
    (h : t i ≤ n) (g : n < t (i+1)) : piece t n = i := by
  have ha := Nat.le_findGreatest (P := fun j => t j ≤ n) ((ht.id_le i).trans h) h
  have hb : t (piece t n) ≤ n := Nat.findGreatest_spec
    (P := fun j => t j ≤ n) ((ht.id_le i).trans h) h
  exact le_antisymm (Nat.le_of_lt_succ (ht.lt_iff_lt.mp (lt_of_le_of_lt hb g))) ha

theorem piece_range {t : ℕ → ℕ} (ht : StrictMono t) {n : ℕ}
    (hn : t 0 ≤ n) : t (piece t n) ≤ n ∧ n < t (piece t n+1) := by
  refine ⟨Nat.findGreatest_spec (P := fun j => t j ≤ n) (Nat.zero_le n) hn,?_⟩
  by_contra hg
  have h := le_of_not_gt hg
  have hj := Nat.le_findGreatest (P := fun j => t j ≤ n)
    ((ht.id_le (piece t n+1)).trans h) h
  exact Nat.not_succ_le_self (piece t n) hj

def paste (t : ℕ → ℕ) (w : ℕ → ℕ → Q) (n : ℕ) : Q := w (piece t n) n

theorem paste_eq {t : ℕ → ℕ} (ht : StrictMono t) (w : ℕ → ℕ → Q)
    (hw : ∀ j, w j (t (j+1)) = w (j+1) (t (j+1))) {n i : ℕ}
    (hl : t i ≤ n) (hr : n ≤ t (i+1)) : paste t w n = w i n := by
  unfold paste
  rcases lt_or_eq_of_le hr with h|h
  · rw [piece_known ht hl h]
  rw [h,piece_known ht le_rfl (ht (Nat.lt_succ_self _)),hw]

theorem paste_path {M : Machine Q} {p : ℕ} {A : Set ℕ} {t : ℕ → ℕ}
    (ht : StrictMono t) (w : ℕ → ℕ → Q)
    (hw : ∀ j, w j (t (j+1)) = w (j+1) (t (j+1)))
    (hs : ∀ i, travels M (w i) (t i) (t (i+1)))
    (hv : ∀ i, ∃ n, t i ≤ n ∧ n < t (i+1) ∧ visit M p A (w i) n) :
    accepts M p A := by
  refine ⟨paste t w,t 0,?_,?_⟩
  · intro n hn
    obtain ⟨hl,hr⟩ := piece_range ht hn
    rw [paste_eq ht w hw hl hr.le,paste_eq ht w hw (Nat.le_succ_of_le hl) hr]
    exact hs _ n hl hr
  intro K
  obtain ⟨n,hl,hr,hv⟩ := hv K
  refine ⟨n,(ht.id_le K).trans hl,?_⟩
  unfold visit
  rw [paste_eq ht w hw hl hr.le,paste_eq ht w hw (Nat.le_succ_of_le hl) hr]
  exact hv

end Erdos332.Quota.Law

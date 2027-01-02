import MeshExample

/-! Any admissible schedule of orders and openings can be realized.
The lower bound on spacing makes the resulting width exact. -/
namespace Erdos332.Interlock
set_option autoImplicit false
open Set

theorem Visit.weaken {k N M i g : ℕ} {A B : Set ℕ} (h : Visit k A N i g)
    (sub : A ⊆ B) (lo : M ≤ N) : Visit k B M i g := by
  obtain ⟨X,Y,a,b,c,d,x,y,l,r,s,t⟩ := h
  exact ⟨X,Y,a,b,c,d,x,y,l.trans sub,r.trans sub,lo.trans s,t⟩

private def cursor (f : ℕ → ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => f n (cursor f n) + cursor f n + 1

private theorem cursor_rises (f : ℕ → ℕ → ℕ) : StrictMono (cursor f) := by
  apply strictMono_nat_of_lt_succ
  intro i
  rw [cursor]
  omega

theorem realize (k : ℕ) (i g : ℕ → ℕ) (zero : g 0 = 0)
    (rising : ∀ j, g j < g (j+1))
    (lim : ∀ j, g (j+1) ≤ g j + baseline k (i j) + baseline k (i j+1))
    (safe : ∀ j, g j = 0 ∨ k+2 ≤ g j) :
    ∃ A, Series k A i g ∧ Spaced A (k+2) ∧ Grow A (k+2) ∧
      ∀ C, Width A C ↔ k+2 ≤ C := by
  classical
  let slot := fun n => (Nat.unpair n).1
  have build : ∀ n N, ∃ E : Set ℕ, ∃ L : ℕ, Visit k E N (i (slot n)) (g (slot n)) ∧
      Spaced E (k+2) ∧ ∀ x ∈ E, N ≤ x ∧ x+(k+2) ≤ L := by
    intro n N
    obtain ⟨E,fin,h,l,sp⟩ := make_pair k (i (slot n)) N (g (slot n))
    obtain ⟨L,up⟩ := fin.bddAbove
    exact ⟨E,L+(k+2),h,sp (safe _),fun x hx =>
      ⟨l x hx,Nat.add_le_add_right (up hx) _⟩⟩
  choose e f ef using build
  let P := fun n => e n (cursor f n)
  let A := ⋃ n, P n
  have rise := cursor_rises f
  have apart (m n x y : ℕ) (hx : x ∈ P m) (hy : y ∈ P n) (lt : m < n) :
      x+(k+2) ≤ y := by
    have low := ((ef n (cursor f n)).2.2 y hy).1
    have high := ((ef m (cursor f m)).2.2 x hx).2
    have mid := rise.monotone (show m+1 ≤ n from lt)
    rw [cursor] at mid
    omega
  have space : Spaced A (k+2) := by
    intro x hx y hy lt
    obtain ⟨m,hm⟩ := mem_iUnion.mp hx
    obtain ⟨n,hn⟩ := mem_iUnion.mp hy
    rcases lt_trichotomy m n with p|p|p
    · exact apart m n x y hm hn p
    · subst n
      exact (ef m _).2.1 x hm y hn lt
    · have := apart n m y x hn hm p
      omega
  have seq : Series k A i g := by
    refine ⟨zero,rising,lim,?_⟩
    intro N j
    let n := Nat.pair j N
    have hn : N ≤ n := Nat.right_le_pair _ _
    have atn := (ef n (cursor f n)).1
    rw [show slot n = j by simp [slot,n]] at atn
    exact atn.weaken (subset_iUnion P n) (hn.trans (rise.id_le n))
  exact ⟨A,seq,space,seq.grow,fun _ => seq.exact_width space⟩

end Erdos332.Interlock

import SlotBounds332
import Online332

/-! Failure at bounded anticipation, even along a subsequence of positions.
At the left endpoint the assignment is already fixed before the right endpoint
has appeared. A counter controls which distances recur in the final input.
Only one output bit (red membership) needs any lookahead constraint. -/

namespace Erdos332.Anticipation

open Set Staircase
set_option autoImplicit false

def Reads (h : ℕ → ℕ) (R : Tape → Tape) : Prop :=
  ∀ a a' n, agree (n+h n+1) a a' → R a n = R a' n

def Cofrequent (A : Set ℕ) : Prop := ∃ L : ℕ, ∀ z : ℤ, L < z.natAbs → z ∈ D_A A

structure Spacing (h b : ℕ → ℕ) (L : ℕ) (u : ℕ → ℕ) : Prop where
  slack : ∀ i, h (u i) ≤ L
  gap : ∀ i, u i + L + 3*i + 2 ≤ u (i+1)
  count : ∀ i, ∀ n ≥ u i, 2*i+2 ≤ b n

variable {h b : ℕ → ℕ} {L : ℕ} {u : ℕ → ℕ}

theorem spacing_of_failure (hn : ¬Grows h) (hb : Grows b) :
    ∃ L u, Spacing h b L u := by
  obtain ⟨L,hL⟩ := not_forall.mp hn
  have large (N : ℕ) : ∃ n ≥ N, h n ≤ L := by
    by_contra he
    exact hL ⟨N,fun n hN => le_of_not_gt (fun hl => he ⟨n,hN,hl.le⟩)⟩
  choose v hv using large
  choose p hp using hb
  let u : ℕ → ℕ := Nat.rec (v (p 2)) (fun i y =>
    v (y+L+3*i+2+p (2*(i+1)+2)))
  refine ⟨L,u,?_⟩
  have ok (i : ℕ) : h (u i) ≤ L ∧ p (2*i+2) ≤ u i := by
    cases i with
    | zero => exact ⟨(hv _).2,(hv _).1⟩
    | succ i =>
      have := hv (u i+L+3*i+2+p (2*(i+1)+2))
      exact ⟨this.2,le_trans (Nat.le_add_left _ _) this.1⟩
  exact ⟨fun i => (ok i).1,fun i => (Nat.le_add_right _ _).trans (hv _).1,
    fun i n hN => hp _ n ((ok i).2.trans hN)⟩

/-- Probe a left endpoint on the already committed prefix, followed by zeroes. -/
def ask (R : Tape → Tape) (p : Tape) (z : ℕ) : Bool :=
  R (fun x => p x || decide (x=z)) z

/-- If red is chosen, cycle through all widths above L by the number of red hits.
Otherwise offset the cycle by the current red count. -/
def span (L i r : ℕ) (red : Bool) : ℕ :=
  if red then L+1+(Nat.unpair r).1 else L+1+r+(Nat.unpair i).1

def staged (u : ℕ → ℕ) (L : ℕ) (R : Tape → Tape) : ℕ → Tape × ℕ
  | 0 => (fun _ => false,0)
  | i+1 =>
    let p := staged u L R i
    let r := ask R p.1 (u i)
    let w := span L i p.2 r
    ((fun x => p.1 x || decide (x = u i ∨ x = u i+w)),p.2+(if r then 1 else 0))

def rank (u : ℕ → ℕ) (L : ℕ) (R : Tape → Tape) (i : ℕ) := (staged u L R i).2

def red (u : ℕ → ℕ) (L : ℕ) (R : Tape → Tape) (i : ℕ) :=
  ask R (staged u L R i).1 (u i)

def spanAt (u : ℕ → ℕ) (L : ℕ) (R : Tape → Tape) (i : ℕ) :=
  span L i (rank u L R i) (red u L R i)

def pairAt (u : ℕ → ℕ) (L : ℕ) (R : Tape → Tape) (i x : ℕ) : Prop :=
  x = u i ∨ x = u i+spanAt u L R i

open scoped Classical in
noncomputable def input (u : ℕ → ℕ) (L : ℕ) (R : Tape → Tape) : Tape :=
  fun x => decide (∃ i, pairAt u L R i x)

variable {R : Tape → Tape}

theorem in_input {x : ℕ} :
    x ∈ ones (input u L R) ↔ ∃ i, pairAt u L R i x := by
  simp [ones,input]

theorem rank_step (u : ℕ → ℕ) (L : ℕ) (R : Tape → Tape) (i : ℕ) :
    rank u L R (i+1) = rank u L R i + (if red u L R i then 1 else 0) := rfl

theorem rank_mono (u : ℕ → ℕ) (L : ℕ) (R : Tape → Tape) : Monotone (rank u L R) :=
  monotone_nat_of_le_succ (by intro i; rw [rank_step]; omega)

theorem rank_le (u : ℕ → ℕ) (L : ℕ) (R : Tape → Tape) (i : ℕ) :
    rank u L R i ≤ i := by
  induction i with
  | zero => exact le_rfl
  | succ i ih => rw [rank_step]; split <;> omega

theorem span_bounds (u : ℕ → ℕ) (L : ℕ) (R : Tape → Tape) (i : ℕ) :
    L < spanAt u L R i ∧ spanAt u L R i ≤ L+1+2*i := by
  have := rank_le u L R i
  have := Nat.unpair_left_le (rank u L R i)
  have := Nat.unpair_left_le i
  unfold spanAt span
  split <;> omega

theorem staged_spec (u : ℕ → ℕ) (L : ℕ) (R : Tape → Tape) (i x : ℕ) :
    (staged u L R i).1 x = true ↔ ∃ j < i, pairAt u L R j x := by
  induction i with
  | zero => simp [staged]
  | succ i ih =>
    change ((staged u L R i).1 x || decide (x=u i ∨ x=u i+spanAt u L R i)) = true ↔ _
    rw [Bool.or_eq_true,decide_eq_true_eq,ih]
    constructor
    · rintro (⟨j,hj,hp⟩|hp)
      · exact ⟨j,by omega,hp⟩
      · exact ⟨i,by omega,hp⟩
    · rintro ⟨j,hj,hp⟩
      by_cases he : j = i
      · subst j; exact Or.inr hp
      · exact Or.inl ⟨j,by omega,hp⟩

theorem spacing_mono (hs : Spacing h b L u) : StrictMono u := by
  apply strictMono_nat_of_lt_succ
  intro i
  have := hs.gap i
  omega

theorem separate (hs : Spacing h b L u) {i j x y : ℕ} (hij : i < j)
    (hi : pairAt u L R i x) (hj : pairAt u L R j y) : x+i < y := by
  have := (hs.gap i).trans ((spacing_mono hs).monotone (show i+1 ≤ j from hij))
  have := span_bounds u L R i
  unfold pairAt at hi hj
  omega

theorem prediction (hs : Spacing h b L u) (hr : Reads h R) (i : ℕ) :
    R (input u L R) (u i) = red u L R i := by
  unfold red ask
  apply hr
  intro x hx
  apply Bool.eq_iff_iff.mpr
  rw [Bool.or_eq_true,decide_eq_true_eq,staged_spec]
  change x ∈ ones (input u L R) ↔ _
  rw [in_input]
  constructor
  · rintro ⟨j,hj⟩
    rcases lt_trichotomy j i with he|he|he
    · exact Or.inl ⟨j,he,hj⟩
    · subst j
      have := span_bounds u L R i
      have := hs.slack i
      unfold pairAt at hj
      exact Or.inr (by omega)
    · have := (hs.gap i).trans ((spacing_mono hs).monotone (show i+1 ≤ j from he))
      have := hs.slack i
      unfold pairAt at hj
      omega
  · rintro (⟨j,_,hj⟩|rfl)
    · exact ⟨j,hj⟩
    · exact ⟨i,Or.inl rfl⟩

theorem sparse_input (hs : Spacing h b L u) (R : Tape → Tape) :
    BanachZero (ones (input u L R)) ∧ ∀ n,
      (ones (input u L R) ∩ Iic n).ncard ≤ b n := by
  have two : ∀ i, ∃ x y, ∀ n, pairAt u L R i n → n=x ∨ n=y :=
    fun i => ⟨u i,u i+spanAt u L R i,fun _ e => e⟩
  constructor
  · apply SlotBounds.zero_density two ?_ (fun _ hn => in_input.mp hn)
    exact fun hij hj hi => Or.inl (separate hs hij hi hj)
  · intro n
    refine SlotBounds.count (X := ones (input u L R) ∩ Iic n) two (fun x hx => in_input.mp hx.1) (fun i _ => i) _
      ?_ (fun _ _ _ _ _ _ _ _ he => he)
    intro x hx i ht
    have hu : x ≤ n := hx.2
    unfold pairAt at ht
    exact hs.count i n (by omega)

end Erdos332.Anticipation

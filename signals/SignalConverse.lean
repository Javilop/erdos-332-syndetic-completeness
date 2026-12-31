import SignalTail
import SignalMix

/-! The three aggregate statistics are sufficient for precisely the stated width. -/
namespace Erdos332.Signal

open Set
open scoped Classical
set_option autoImplicit false

theorem bounded_rows {A : Set ℕ} {b M B : ℕ}
    (small : ∀ x ∈ A, ∀ y ∈ A, b < y-x → y-x ≤ b+M → x < B)
    {xs : List ℕ} (hs : xs.Pairwise (· < ·)) (ha : ∀ x ∈ xs, x ∈ A) (L t : ℕ)
    (ht : ∀ x ∈ xs, t ≤ x) : near b M (scan L xs) ≤ (B-t)*(b+M+1) := by
  induction xs generalizing t with
  | nil => simp [near,scan]
  | cons x xs ih =>
    obtain ⟨hl,hs'⟩ := List.pairwise_cons.mp hs
    have hh := ih hs' (fun y hy => ha y (by simp [hy])) (x+1) hl
    have he : near b M (scan L (x::xs)) = near b M (row L x xs) + near b M (scan L xs) := by
      simp [near,scan,List.filter_append]
    rw [he]
    have htx := ht x (by simp)
    by_cases h : x < B
    · have hrow := near_cap (row_unique hs' hl (L:=L)) b M
      have hw : 1 + (B-(x+1)) ≤ B-t := by omega
      have hi := Nat.mul_le_mul_right (b+M+1) hw
      rw [Nat.add_mul,one_mul] at hi
      exact (Nat.add_le_add hrow hh).trans hi
    · have h0 : near b M (row L x xs) = 0 := by
        unfold near
        rw [List.length_eq_zero_iff]
        apply List.eq_nil_iff_forall_not_mem.mpr
        intro d hd
        obtain ⟨hr,hm⟩ := List.mem_filter.mp hd
        obtain ⟨y,hy,rfl⟩ := row_mem hr
        obtain ⟨h1,h2⟩ := of_decide_eq_true hm
        exact h (small x (ha x (by simp)) y (ha y (by simp [hy])) h1 h2)
      rw [h0,zero_add]
      exact hh.trans (Nat.mul_le_mul_right _ (by omega))

def abundant (A : Set ℕ) (M K : ℕ) : Prop :=
  ∀ b N : ℕ, ∃ xs : List ℕ, xs.Pairwise (· < ·) ∧ (∀ x ∈ xs, x ∈ A) ∧ N < xs.length ∧
    xs.length ≤ K * near b M (scan xs.length xs)

theorem positive_hits {A : Set ℕ} {M K : ℕ} (ha : abundant A M K) (b : ℕ) :
    ∃ d ∈ D_A A, (b:ℤ) < d ∧ d ≤ (b:ℤ)+M := by
  by_contra hn
  let T : Set ℤ := Ioc (b:ℤ) ((b:ℤ)+M)
  have ht : ∀ d ∈ T, (witnesses A d).Finite := by
    intro d hd
    by_contra hi
    exact hn ⟨d,hi,hd.1,hd.2⟩
  obtain ⟨C,hC⟩ := (((finite_Ioc (b:ℤ) ((b:ℤ)+M)).biUnion ht).image Prod.snd).bddAbove
  have sm : ∀ x ∈ A, ∀ y ∈ A, b < y-x → y-x ≤ b+M → x < C+1 := by
    intro x hx y hy h1 h2
    have hle : x ≤ C := by
      apply hC
      have ht' : (y:ℤ)-x ∈ T := ⟨by omega,by omega⟩
      exact ⟨(y,x),mem_biUnion ht' ⟨hy,hx,rfl⟩,rfl⟩
    omega
  let R := K * ((C+1-0)*(b+M+1))
  obtain ⟨xs,hs,hm,hl,many⟩ := ha b R
  have hb := bounded_rows sm hs hm xs.length 0 (fun x _ => Nat.zero_le _)
  have hK : xs.length ≤ R := many.trans (Nat.mul_le_mul_left _ hb)
  omega

theorem width_of_abundant {A : Set ℕ} {M K : ℕ} (ha : abundant A M K) : width A M := by
  intro z
  by_cases hz : 0 < z
  · obtain ⟨d,hd,h1,h2⟩ := positive_hits ha (z-1).toNat
    exact ⟨d,hd,by omega,by omega⟩
  by_cases hn : z + M ≤ 0
  · obtain ⟨d,hd,h1,h2⟩ := positive_hits ha (-(z+M)).toNat
    have he : -d ∈ D_A A := by
      refine (mem_iff A _).mpr fun N => ?_
      obtain ⟨x,y,hx,hy,hx',hy',hh⟩ := (mem_iff A d).mp hd N
      exact ⟨y,x,hy,hx,hy',hx',by omega⟩
    exact ⟨-d,he,by omega,by omega⟩
  obtain ⟨d,hd,_⟩ := positive_hits ha 0
  refine ⟨0,(mem_iff A 0).mpr ?_,by omega,by omega⟩
  intro N
  obtain ⟨x,_,hx,_,hh,_⟩ := (mem_iff A d).mp hd N
  exact ⟨x,x,hx,hx,hh,hh,by omega⟩

theorem width_of_sample {A : Set ℕ} {M : ℕ} (ha : admits A M) : width A M := by
  apply width_of_abundant (K:=2*(M+1)^2)
  intro b N
  obtain ⟨xs,hs,hm,hl,hp⟩ := ha (2*b+M+1) N
  have he := many_pairs (b:=b) rfl hp
  rw [Nat.add_mul,one_mul] at he
  exact ⟨xs,hs,hm,hl,by omega⟩

theorem exact_at (A : Set ℕ) (M : ℕ) : admits A M ↔ width A M :=
  ⟨width_of_sample,sample_of_width⟩

def answer (A : Set ℕ) : Prop := ∃ M : ℕ, 0 < M ∧ admits A M

theorem exact (A : Set ℕ) : answer A ↔ HasBoundedGaps (D_A A) := by
  simp only [answer,HasBoundedGaps,exact_at,width]

theorem aggregate_suffices (A : Set ℕ) : answer A → HasBoundedGaps (D_A A) := (exact A).mp

end Erdos332.Signal

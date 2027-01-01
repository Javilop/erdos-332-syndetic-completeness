import TailHoles

namespace Erdos332.Quota.Law.Fixed.Inspection.Tail
set_option autoImplicit false

/-! The very same finite test becomes necessary as well as
sufficient if the right endpoint is allowed to be arbitrarily late. -/

variable {A : Set ℕ} {m R k : ℕ}

theorem realise (hm : 0 < m) (h : exactWidth A m) (R : ℕ) :
    ∃ N, stripe (trim A R) N R m := by
  have ha (d q : ℕ) : ∃ a ≥ q, a ∈ A ∧ ((d : ℤ) ∈ D_A A → a+d ∈ A) := by
    by_cases hd : (d : ℤ) ∈ D_A A
    · obtain ⟨x,y,hx,hy,_,hl,he⟩ := (mem_iff ..).mp hd q
      exact ⟨y,hl,hy,fun _ => by rwa [show y+d = x by omega]⟩
    obtain ⟨_,hg,_,_⟩ := h 1
    obtain ⟨x,_,hx,_,hl,_,_⟩ := (mem_iff ..).mp hg q
    exact ⟨x,hl,hx,fun hp => (hd hp).elim⟩
  choose f hf using ha
  let x : ℕ → ℕ := Nat.rec (f 1 R) (fun i a => f (i+2) (a+(i+1)+1))
  have hs (i : ℕ) : x i + (i+1) < x (i+1) := (hf (i+2) (x i+(i+1)+1)).1
  have hx : StrictMono x := strictMono_nat_of_lt_succ fun i => by have := hs i;omega
  have hl (i : ℕ) : R ≤ x i := le_trans (hf 1 R).1 (hx.monotone (Nat.zero_le i))
  have hc (i : ℕ) : x i ∈ A ∧ ((↑(i+1 : ℕ) : ℤ) ∈ D_A A → x i+(i+1) ∈ A) := by
    cases i with
    | zero => exact (hf 1 R).2
    | succ i => exact (hf (i+2) (x i+(i+1)+1)).2
  have he (i j : ℕ) (hij : i < j) : x i+(i+1) < x j :=
    (hs i).trans_le (hx.monotone (show i+1 ≤ j from hij))
  refine ⟨x R,x,⟨fun i hi => ⟨hl i,he i R hi,hl i,(hc i).1⟩,
    fun i j hij _ => he i j hij⟩,fun z _ => ?_⟩
  obtain ⟨d,hd,h1,h2⟩ := (unsigned hm).mp h (z+1) (by omega)
  have heq : d-1+1 = d := by omega
  exact ⟨d-1,by omega,by omega,(hl (d-1)).trans (Nat.le_add_right _ _),
    (hc (d-1)).2 (by rwa [heq])⟩

theorem rising {s : ℕ → ℕ} (h : valid k R s) (i : ℕ) (hi : i ≤ k) :
    stairs i ≤ s i := by
  induction i with
  | zero => exact Nat.zero_le _
  | succ i ih => exact (cost_mono (ih (by omega))).trans (h.2 i hi).1

theorem exact_depth (hm : 0 < m) (h : exactWidth A m) (hk : m ≤ stairs (k+1)) (R : ℕ) :
    ∃ N, test (trim A R) N (k+1) R := by
  obtain ⟨N,hn⟩ := realise hm h R
  refine ⟨N,fun s hs => ⟨k,by omega,?_⟩⟩
  have hu := rising hs k (by omega)
  exact bigger (hk.trans (cost_mono hu)) (mono_stripe hn (hs.2 k (by omega)).2)

def unlimited (A : Set ℕ) :=
  ∃ k, ∀ R, ∃ N, test (trim A R) N k R

theorem exact (A : Set ℕ) : unlimited A ↔ HasBoundedGaps (D_A A) := by
  constructor
  · rintro ⟨l,hl⟩
    exact sufficient (k := l) (fun t => ⟨t,le_rfl,hl t⟩)
  rintro ⟨q,hq,hw⟩
  exact ⟨q+1,exact_depth hq hw ((Nat.le_succ q).trans (stairs_strict.id_le _))⟩

theorem unconditional {s : ℕ → ℕ} (hs : valid k R s) (h : R < stairs k) :
    False := by
  have hu := rising hs k le_rfl
  cases k with
  | zero => exact (Nat.not_lt_zero _ h)
  | succ l =>
    have := (hs.2 l (by omega)).2
    omega

end Erdos332.Quota.Law.Fixed.Inspection.Tail

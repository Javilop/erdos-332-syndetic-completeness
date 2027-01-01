import TailTopology

namespace Erdos332.Quota.Law.Fixed.Inspection.Tail
set_option autoImplicit false

/-! A reduction whose every output contains arbitrarily long
intervals. Each bit can remove exactly one finite inspection window. -/
variable {A : Set ℕ} {R k i j : ℕ}

def stairs : ℕ → ℕ
  | 0 => 0
  | i+1 => priceAt (stairs i)

theorem stairs_strict : StrictMono stairs := by
  apply strictMono_nat_of_lt_succ
  intro i
  change stairs i < priceAt (stairs i)
  have := jump (stairs i)
  omega

theorem stairs_valid (h : stairs k ≤ R) : valid k R stairs := by
  refine ⟨rfl,fun i hi => ⟨le_rfl,?_⟩⟩
  exact (stairs_strict.monotone (show i+1 ≤ k from hi)).trans h

theorem hole (h : stairs k ≤ R) (he : ∀ i ≥ R, i < horizon R → i ∉ A) :
    ¬inspect A k R := by
  intro hf
  obtain ⟨i,_,x,⟨hx,_⟩,_⟩ := hf stairs (stairs_valid h)
  obtain ⟨_,hu,hl,ha⟩ := hx 0 (lt_of_lt_of_le (Nat.succ_pos _) (stairs_strict.id_le _))
  exact he _ hl (by omega) ha

theorem cofinite_full (h : ∀ i ≥ R, i ∈ A) (hr : 0 < R) : inspect A 1 R := by
  apply (one _ _ hr).mpr
  have hn : needed R ≤ horizon R := by have := roomy R; omega
  have hu : stripe Set.univ (horizon R) R 1 := fit_inside hn (fun _ _ => trivial)
  have he := (tol_iff (by decide : 0 < 1) hr).mpr hu
  rw [← tol_trim] at he
  exact stripe_more (show trim Set.univ R ⊆ trim A R from fun _ p => ⟨p.1,h _ p.1⟩)
    ((tol_iff (by decide) hr).mp he)

def gate : ℕ → ℕ
  | 0 => 1
  | i+1 => horizon (gate i) + i + 1

theorem gate_gap (i : ℕ) : gate i < horizon (gate i) ∧ horizon (gate i)+i < gate (i+1) := by
  have := roomy (gate i)
  change gate i < horizon (gate i) ∧ horizon (gate i)+i < horizon (gate i)+i+1
  omega

theorem gate_strict : StrictMono gate := strictMono_nat_of_lt_succ fun i => by
  have := gate_gap i
  omega

def punched (a : Tape) := {x : ℕ | ∀ i, gate i ≤ x → x < horizon (gate i) → a i = false}

theorem punched_cont : Continuous (fun a => tape (punched a)) := by
  apply continuous_pi
  intro i
  constructor
  intro S _
  apply open_local (P := fun a => tape (punched a) i ∈ S) (i+1)
  intro a b h
  have he : tape (punched a) i = tape (punched b) i := by
    apply Bool.eq_iff_iff.mpr
    rw [tape_reads,tape_reads]
    have he (j : ℕ) (hj : gate j ≤ i) : a j = b j :=
      h j (Nat.lt_succ_of_le ((gate_strict.id_le _).trans hj))
    exact ⟨fun ha j hj hx => (he j hj).symm.trans (ha j hj hx),
      fun hb j hj hx => (he j hj).trans (hb j hj hx)⟩
  rw [he]
  exact id

def thick (A : Set ℕ) := ∀ n : ℕ, ∃ u ≥ n, ∀ i ≤ n, u+i ∈ A

theorem padded (a : Tape) : thick (punched a) := by
  intro n
  have hs : n ≤ gate n := gate_strict.id_le n
  have := gate_gap n
  refine ⟨horizon (gate n),by omega,?_⟩
  intro i hi j h1 h2
  rcases Nat.lt_trichotomy j n with h|h|h
  · have := gate_gap j
    have := gate_strict.monotone (show j+1 ≤ n from h)
    omega
  · subst j;omega
  have := gate_strict.monotone (show n+1 ≤ j from h)
  omega

theorem full_differences (h : thick A) : D_A A = Set.univ := by
  ext d
  refine iff_of_true ((mem_iff ..).mpr ?_) trivial
  intro n
  obtain ⟨u,hu,hh⟩ := h (n+d.natAbs)
  exact ⟨u+d.toNat,u+(-d).toNat,hh _ (by omega),hh _ (by omega),by omega,by omega,by omega⟩

theorem stopped {a : Tape} (h : eventuallyZero a) :
    ∃ t, ∀ r ≥ t, inspect (punched a) 1 r := by
  obtain ⟨n,hn⟩ := h
  refine ⟨gate n+1,fun r hr => cofinite_full ?_ (by omega)⟩
  intro i hi j _ hj
  apply hn
  by_contra! hlt
  have := gate_gap j
  have := gate_strict.monotone (show j+1 ≤ n from hlt)
  omega

theorem forced {a : Tape} (h : stable (punched a)) : eventuallyZero a := by
  obtain ⟨l,t,ht⟩ := h
  refine ⟨t + stairs l,fun j hj => ?_⟩
  have hh : j ≤ gate j := gate_strict.id_le j
  by_contra hn
  exact hole (A := punched a) (R := gate j) (k := l) (by omega : stairs l ≤ gate j)
    (fun _ h1 h2 hp => hn (hp j h1 h2)) (ht _ (by omega))

end Erdos332.Quota.Law.Fixed.Inspection.Tail

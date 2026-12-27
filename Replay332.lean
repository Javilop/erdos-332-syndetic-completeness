import ThinBounds332

/-! Finite replay, independently of any decision about infinite sets.
For monotone schedule h the bit in colour v at position n is determined
by an explicit finite computation on n+h n+1 input bits. -/

namespace Erdos332.Thinning

set_option autoImplicit false

private def scan (p : ℕ → Bool) (T : ℕ) : Option ℕ :=
  if e : ∃ x ≤ T, p x = true then some (Nat.find e) else none

private theorem scan_iff (p : ℕ → Bool) (T x : ℕ) :
    scan p T = some x ↔ x ≤ T ∧ p x = true ∧ ∀ z < x, p z ≠ true := by
  unfold scan
  split
  · rename_i h
    rw [Option.some.injEq,Nat.find_eq_iff h]
    exact ⟨fun ⟨⟨hx,hp⟩,hz⟩ => ⟨hx,hp,fun z hl he => hz z hl ⟨hl.le.trans hx,he⟩⟩,
      fun ⟨hx,hp,hz⟩ => ⟨⟨hx,hp⟩,fun z hl he => hz z hl he.2⟩⟩
  · rename_i h
    exact ⟨(fun he => by cases he),fun hh => (h ⟨x,hh.1,hh.2.1⟩).elim⟩

private def legal (a : Tape) (h : ℕ → ℕ) (i : ℕ) (prior : Fin i → ℕ → Option ℕ)
    (x : ℕ) : Bool :=
  decide (cost i ≤ h x ∧ a x = true ∧ a (x+d i) = true ∧
    ∀ j : Fin i, ∀ p ≤ x+d i+i, prior j (x+d i+i) = some p → p+d j+i < x)

/-- Only starts up to T can be returned. Each recursive request has a
strictly lower index and its own explicit finite cutoff. -/
def replay (a : Tape) (h : ℕ → ℕ) (i T : ℕ) : Option ℕ :=
  scan (legal a h i (fun j t => replay a h j.val t)) T
termination_by i
decreasing_by exact j.isLt

theorem replay_iff (a : Tape) (h : ℕ → ℕ) (i T x : ℕ) :
    replay a h i T = some x ↔ x ≤ T ∧ start (ones a) h i = some x := by
  induction i using Nat.strong_induction_on generalizing T x with
  | ind i ih =>
    let p := legal a h i (fun j t => replay a h j.val t)
    have ok (z : ℕ) : p z = true ↔ ready (ones a) h i z := by
      unfold p legal
      rw [decide_eq_true_eq]
      constructor
      · rintro ⟨hl,hx,hy,hz⟩
        exact ⟨hl,hx,hy,fun j hj u hu he =>
          hz ⟨j,hj⟩ u hu ((ih j hj _ _).mpr ⟨hu,he⟩)⟩
      · rintro ⟨hl,hx,hy,hz⟩
        exact ⟨hl,hx,hy,fun j u hu he =>
          hz j.val j.isLt u hu ((ih j.val j.isLt _ _).mp he).2⟩
    rw [replay,scan_iff,start_iff]
    change (x ≤ T ∧ p x = true ∧ ∀ z < x, p z ≠ true) ↔ _
    simp only [ne_eq,ok]

/-- Every input bit outside the visible prefix is set to false. -/
def readAt (h : ℕ → ℕ) (n K v : ℕ) (data : Fin (n+K+1) → Bool) : Bool :=
  let a := fun x => if hx : x < n+K+1 then data ⟨x,hx⟩ else false
  decide (∃ i ≤ K, c i = v ∧ cost i ≤ K ∧
    ∃ x ≤ n, replay a h i n = some x ∧ (n = x ∨ n = x + d i))

theorem readAt_spec (a : Tape) {h : ℕ → ℕ} (n K v : ℕ)
    (safe : ∀ x ≤ n, n-x ≤ h x → h x ≤ K) :
    readAt h n K v (fun x => a x.val) = tape h a v n := by
  let t : Tape := fun x => if x < n+K+1 then a x else false
  have he : agree (n+K+1) t a := fun i hi => ite_eq_left hi
  apply Bool.eq_iff_iff.mpr
  rw [show tape h a v n = true ↔ n ∈ piece (ones a) h v by
    change n ∈ ones (tape h a v) ↔ _
    rw [tape_ones]]
  have ha : n ∈ piece (ones t) h v ↔ n ∈ piece (ones a) h v :=
    piece_local_at K safe (fun i hi => by simp only [ones,Set.mem_ofPred,he i (by omega)]) v
  rw [← ha]
  unfold readAt
  dsimp only
  rw [decide_eq_true_eq]
  constructor
  · rintro ⟨i,_,hc,_,x,_,hx,hn⟩
    exact ⟨i,hc,x,((replay_iff t h i n x).mp hx).2,hn⟩
  · rintro ⟨i,hc,x,hx,hn⟩
    have hu : x ≤ n := by omega
    have hb := ((start_iff _ _ _ _).mp hx).1.1
    have := width_le i
    have hK := hb.trans (safe x hu (by omega))
    have := count_le i
    exact ⟨i,by omega,hc,hK,x,hu,(replay_iff t h i n x).mpr ⟨hu,hx⟩,hn⟩

def readBit (h : ℕ → ℕ) (n v : ℕ) := readAt h n (h n) v

theorem readBit_spec (a : Tape) {h : ℕ → ℕ} (hm : Monotone h) (n v : ℕ) :
    readBit h n v (fun x => a x.val) = tape h a v n :=
  readAt_spec a n (h n) v (fun _ hx _ => hm hx)

end Erdos332.Thinning

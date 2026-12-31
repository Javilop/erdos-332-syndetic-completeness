import PatchController

/-! No common shift is needed across blocks. A block can reappear near
the origin. Its top free digit supplies a fresh translate in the tail. -/
namespace Erdos332.Patch
open Set
open scoped Classical
noncomputable section
set_option autoImplicit false

def contains (A : Set ℕ) (f : ℕ → Prop) (p : ℕ → ℕ) : Prop :=
  ∀ d, f d → ∃ t : ℕ, ∀ a ∈ fan (p d) d, t+a ∈ A

theorem self_contains (f : ℕ → Prop) (p : ℕ → ℕ) : contains (stack f p) f p :=
  fun d hd => ⟨3^d,fun a ha => ⟨d,hd,a,ha,rfl⟩⟩

theorem subgroup {A : Set ℕ} {f : ℕ → Prop} {p : ℕ → ℕ} (h : contains A f p)
    {q : ℕ} (hr : returns f p q) {z : ℤ} (hz : (3:ℤ)^q ∣ z) : z ∈ D_A A := by
  apply (mem_iff _ _).mpr
  intro N
  obtain ⟨d,hd,hf,hq⟩ := hr (q+N+2*z.natAbs+1)
  obtain ⟨t,ht⟩ := h d hf
  rw [hq] at ht
  cases d with
  | zero => omega
  | succ d =>
    have he : d < (3:ℕ)^d := Nat.lt_pow_self (by decide)
    have hu : (d:ℤ) < (3:ℤ)^d := by exact_mod_cast he
    obtain ⟨a,ha,b,hb,hab⟩ := realize (n := d) (by omega : q ≤ d) z hz (by omega) (by omega)
    have ok : ∀ x ∈ fan q d, t+(3^d+x) ∈ A :=
      fun x hx => ht _ ⟨x,hx,Or.inr ⟨by omega,rfl⟩⟩
    exact ⟨_,_,ok _ ha,ok _ hb,by omega,by omega,by omega⟩

theorem inherited {A : Set ℕ} {f : ℕ → Prop} {p : ℕ → ℕ} (h : contains A f p)
    {M : ℕ} (hb : gap (stack f p) M) : gap A M := by
  obtain ⟨z,hz,h1,h2⟩ := hb 1
  obtain ⟨q,hq,hdiv⟩ := (spectrum _ _ (by omega : z ≠ 0)).mp hz
  have hh := Nat.le_of_dvd (Int.natAbs_pos.mpr (by omega : z ≠ 0))
    (Int.natAbs_dvd_natAbs.mpr hdiv)
  have hd : (3:ℕ)^q ≤ z.natAbs := by simpa [Int.natAbs_pow] using hh
  exact grid_gap (q := q) (by omega) (fun _ hz => subgroup h hq hz)

/-- Which supplied lists suffice at a prescribed bound, when arbitrary
and unrelated translates and all supersets are allowed? -/
theorem transfer_gap {emit : ℕ → Prop} {track : ℕ → ℕ} (Y : MatrixBits)
    {k : ℕ} (ht : ∀ d, emit d → track d < k) (M : ℕ) :
    (∀ A, contains A emit (fun d => reset Y (track d) d) → gap A M) ↔
      ∃ i < k, release emit track i ∧ ∃ s, clear Y i s ∧ 3^s ≤ M := by
  exact ⟨fun h => (path_gap Y ht M).mp (h _ (self_contains _ _)),
    fun h _ ha => inherited ha ((path_gap Y ht M).mpr h)⟩

theorem transfer_any {emit : ℕ → Prop} {track : ℕ → ℕ} (Y : MatrixBits)
    {k : ℕ} (ht : ∀ d, emit d → track d < k) :
    (∀ A, contains A emit (fun d => reset Y (track d) d) → HasBoundedGaps (D_A A)) ↔
      ∃ i < k, release emit track i ∧ ¬ frequent Y i := by
  constructor
  · intro h
    obtain ⟨M,_,hg⟩ := h _ (self_contains _ _)
    obtain ⟨i,hi,hr,s,hs,_⟩ := (path_gap Y ht M).mp hg
    refine ⟨i,hi,hr,?_⟩
    intro hy
    obtain ⟨m,hm,hb⟩ := hy s
    exact Bool.false_ne_true ((hs m hm).symm.trans hb)
  · rintro ⟨i,hi,hr,hn⟩ A ha
    unfold frequent at hn
    push Not at hn
    obtain ⟨s,hs⟩ := hn
    have hc : clear Y i s := fun m hm => by simpa using hs m hm
    exact ⟨3^s,Nat.pow_pos (by decide),
      (transfer_gap Y ht _).mpr ⟨i,hi,hr,s,hc,le_rfl⟩ A ha⟩

end
end Erdos332.Patch

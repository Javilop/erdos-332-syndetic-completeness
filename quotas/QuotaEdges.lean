import QuotaCover

/-! A fixed sparse sampler can encode all vertex cover constraints of a graph. -/
namespace Erdos332.Quota
open Finset
open scoped Classical
set_option autoImplicit false

abbrev Graph := ℕ → ℕ → Prop

def inside (e : ℕ → ℕ) (j : ℕ) := e (2*j+1) - e (2*j)
def leftLabel (e : ℕ → ℕ) (j : ℕ) := inside e (2*j)
def rightLabel (e : ℕ → ℕ) (j : ℕ) := inside e (2*j+1)

def repeatEdge (e : ℕ → ℕ) (G : Graph) : Prop :=
  ∀ x y, G x y → ∀ K, ∃ t ≥ K, ∀ j, start t ≤ j → j < start (t+1) →
    leftLabel e j = x ∧ rightLabel e j = y

def spaced (e : ℕ → ℕ) : Prop := ∀ j, e (2*j+1) + j < e (2*(j+1))

structure emitter (e : ℕ → ℕ) (G : Graph) : Prop where
  inc : StrictMono e
  sep : spaced e
  labels : ∀ j, G (leftLabel e j) (rightLabel e j)
  repeated : repeatEdge e G

def available (G : Graph) : Prop := ∀ x, 0 < x → ∃ y, G x y

def independent (G : Graph) (T : Set ℕ) : Prop :=
  ∀ x y, G x y → x ∈ T → y ∉ T

variable {e : ℕ → ℕ} {G : Graph} {A T : Set ℕ}

theorem one_edge (he : emitter e G) (ha : majority e A) (ht : avoids A T) :
    independent G T := by
  intro x y hexy hx hy
  obtain ⟨p,hp,N,hN⟩ := ha
  obtain ⟨C,hC⟩ := cutoff ht (x+y)
  obtain ⟨t,hK,hl⟩ := he.repeated _ _ hexy (p+N+C)
  have hc : t ≤ start t := start_strict.id_le _
  have hn := hN (4*start (t+1)) (by have hs : t+1 ≤ start (t+1) := start_strict.id_le _; omega)
  let B := e ⁻¹' A
  let l := (t+1)*(start t+1)
  have key : ∀ i, 2*start t ≤ i → i < 2*start t+2*l → 2*i ∈ B → 2*i+1 ∉ B := by
    intro i hi hu h1 h2
    have hcut : C ≤ e (2*i) := le_trans (by omega : C ≤ 2*i) (he.inc.id_le _)
    have hlt : e (2*i) < e (2*i+1) := he.inc (Nat.lt_succ_self _)
    have hj := hl (i/2) (by omega) (by rw [start]; unfold l at hu; omega)
    have hd : inside e i = x ∨ inside e i = y := by
      rcases (show 2*(i/2) = i ∨ 2*(i/2)+1 = i by omega) with hh|hh
      · exact Or.inl (by simpa only [leftLabel,hh] using hj.1)
      exact Or.inr (by simpa only [rightLabel,hh] using hj.2)
    have ht' : inside e i ∈ T := hd.elim (fun h => h.symm ▸ hx) (fun h => h.symm ▸ hy)
    exact hC _ h1 _ h2 hcut (le_trans hcut hlt.le) hlt
      (show inside e i ≤ x+y by omega) ht'
  have hu := many_pairs B key
  have ee : 2*(2*start t+2*l) = 4*start (t+1) := by rw [start]; unfold l; ring
  rw [ee] at hu
  have hm := Nat.mul_le_mul_left (2*p) hu
  have hp' := Nat.mul_le_mul_right (start t) (show p ≤ t by omega)
  change (p+1)*(4*start (t+1)) ≤ p*(2*hits B (4*start (t+1))) at hn
  generalize hits B (4*start (t+1)) = a at hm hn
  unfold l at hm
  rw [start] at hn
  nlinarith only [hn,hm,hp',Nat.zero_le t,Nat.zero_le (start t)]

def controls (G : Graph) := ∀ T, positive T → thick T → ¬independent G T

theorem graph_forces (he : emitter e G) (hc : controls G) (ha : majority e A) :
    HasBoundedGaps (D_A A) := by
  by_contra hn
  obtain ⟨T,ht,hk,h⟩ := (obstruction A).mp hn
  exact hc T ht hk (one_edge he ha h)

theorem colors_force {c : ℕ → ℕ} (he : emitter e (fun x y => c x ≠ c y))
    (h : ∀ i, ¬thick {x | c x = i}) (ha : majority e A) :
    HasBoundedGaps (D_A A) := by
  apply graph_forces he _ ha
  intro T _ hk hi
  obtain ⟨x,_,hx⟩ := hk 1 (by decide)
  apply h (c x)
  intro m hm
  obtain ⟨z,hz,hf⟩ := hk m hm
  refine ⟨z,hz,fun y hy hy' => ?_⟩
  show c y = c x
  by_contra hh
  exact hi y x hh (hf y hy hy') (hx x le_rfl (by omega))

end Erdos332.Quota

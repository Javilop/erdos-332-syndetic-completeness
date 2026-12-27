import Obstruction332
import ThinBounds332

/-! The exact anticipation threshold. No monotonicity of the permitted
anticipation is assumed. The same threshold separates a very weak task on
a promised class from a much stronger task on all inputs. -/

namespace Erdos332.Anticipation

open Set Staircase
open scoped Classical
set_option autoImplicit false

/-- One unknown input with two parts, on a restricted promise. Each part
has to retain only one nonzero recurring distance. -/
def Weak (h b : ℕ → ℕ) : Prop :=
  ∃ R : Tape → Tape, Reads h R ∧
    ∀ a : Tape, Cofrequent (ones a) → BanachZero (ones a) → a ∈ budget b →
      (¬D_A (ones a ∩ ones (R a)) ⊆ {0}) ∧ (¬D_A (ones a \ ones (R a)) ⊆ {0})

/-- Countably many disjoint outputs preserving the entire recurring set.
Both sparsity estimates now concern the union of the outputs. -/
def Strong (h b : ℕ → ℕ) : Prop :=
  ∃ F : Tape → ℕ → Tape, Continuous F ∧ (∀ v, Reads h (fun a => F a v)) ∧
    ∀ a, Pairwise (fun i j => Disjoint (ones (F a i)) (ones (F a j))) ∧
      (∀ v, ones (F a v) ⊆ ones a ∧ D_A (ones (F a v)) = D_A (ones a)) ∧
      BanachZero (⋃ v, ones (F a v)) ∧
      ∀ n, ((⋃ v, ones (F a v)) ∩ Iic n).ncard ≤ b n

variable {h b : ℕ → ℕ}

private theorem lower_envelope (hh : Grows h) (hb : Grows b) :
    ∃ g : ℕ → ℕ, Monotone g ∧ Grows g ∧ (∀ n, g n ≤ h n) ∧ (∀ n, g n ≤ b n) := by
  have E (n : ℕ) : ∃ t : ℕ, ∃ i ≥ n, min (h i) (b i) = t :=
    ⟨_,n,le_rfl,rfl⟩
  let g (n : ℕ) := Nat.find (E n)
  have attained (n : ℕ) : ∃ i ≥ n, min (h i) (b i) = g n := Nat.find_spec (E n)
  have le (n : ℕ) : g n ≤ min (h n) (b n) := Nat.find_min' (E n) ⟨n,le_rfl,rfl⟩
  refine ⟨g,?_,?_,fun n => (le_min_iff.mp (le n)).1,fun n => (le_min_iff.mp (le n)).2⟩
  · intro n m hnm
    obtain ⟨i,hi,he⟩ := attained m
    exact Nat.find_min' (E n) ⟨i,hnm.trans hi,he⟩
  · intro k
    obtain ⟨N,hN⟩ := hh k
    obtain ⟨M,hM⟩ := hb k
    refine ⟨N+M,fun j hj => ?_⟩
    obtain ⟨i,hi,he⟩ := attained j
    rw [← he]
    exact le_min (hN i (by omega)) (hM i (by omega))

theorem strong_of_grows (hh : Grows h) (hb : Grows b) : Strong h b := by
  obtain ⟨g,hm,hg,hl,hr⟩ := lower_envelope hh hb
  obtain ⟨F,hF,hread,hout⟩ := Thinning.arbitrary_anticipation g hm hg
  refine ⟨F,hF,?_,fun a => ?_⟩
  · intro v a a' n he
    have := hl n
    exact hread a a' v n (fun i hi => he i (by omega))
  · obtain ⟨h₁,h₂,h₃,h₄⟩ := hout a
    exact ⟨h₁,h₂,h₃,fun n => (h₄ n).trans (hr n)⟩

private theorem nonzero_of_copy {A B X : Set ℕ} (hA : Cofrequent A)
    (he : D_A B = D_A A) (hs : B ⊆ X) : ¬ D_A X ⊆ {0} := by
  obtain ⟨L,hL⟩ := hA
  let z := (L:ℤ)+1
  have hz : z ∈ D_A B := by rw [he]; exact hL z (by unfold z; omega)
  have hx : z ∈ D_A X := by
    apply (mem_iff _ _).mpr
    intro N
    obtain ⟨x,y,hx,hy,h₁,h₂,he'⟩ := (mem_iff _ _).mp hz N
    exact ⟨x,y,hs hx,hs hy,h₁,h₂,he'⟩
  intro hh
  have : z = 0 := hh hx
  unfold z at this
  omega

theorem weak_of_strong (hs : Strong h b) : Weak h b := by
  obtain ⟨F,_,hr,hout⟩ := hs
  refine ⟨fun a => F a 0,hr 0,fun a hc _ _ => ?_⟩
  obtain ⟨hd,hp,_,_⟩ := hout a
  exact ⟨nonzero_of_copy hc (hp 0).2 (fun n hn => ⟨(hp 0).1 hn,hn⟩),
    nonzero_of_copy hc (hp 1).2 (fun n hn =>
      ⟨(hp 1).1 hn,disjoint_left.mp (hd (by decide : (1:ℕ) ≠ 0)) hn⟩)⟩

theorem grows_of_weak (hb : Grows b) (hw : Weak h b) : Grows h := by
  obtain ⟨R,hr,hw⟩ := hw
  by_contra hn
  obtain ⟨a,hc,hd,hs,he⟩ := obstruction hn hb R hr
  obtain ⟨h₁,h₂⟩ := hw a hc hd hs
  exact he.elim h₁ h₂

/-- Even dips on an arbitrarily thin subsequence of positions suffice for
the negative result. No monotonicity assumption is needed on either schedule. -/
theorem sharp_threshold (h b : ℕ → ℕ) (hb : Grows b) :
    (Weak h b ↔ Grows h) ∧ (Strong h b ↔ Grows h) :=
  ⟨⟨grows_of_weak hb,fun hh => weak_of_strong (strong_of_grows hh hb)⟩,
   ⟨fun hs => grows_of_weak hb (weak_of_strong hs),fun hh => strong_of_grows hh hb⟩⟩

end Erdos332.Anticipation

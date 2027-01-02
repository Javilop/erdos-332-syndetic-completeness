import Pulse

/-! Independent expanded targets. No tactics are needed to identify
the application, measurement, input law or sharpness theorem. -/
namespace Erdos332
open Finset Filter Flux Flux.Law Scan
open scoped Classical
noncomputable section
set_option autoImplicit false

example (A : Set ℕ) :
    erdos_332.answer A → HasBoundedGaps (D_A A) := erdos_332 A

example {p : ℕ} [NeZero p] (f : ZMod p → ZMod p) (B : Finset (ZMod p)) :
    Scan.regular f B ↔
      (∑ h : ZMod p,
        (∑ x : ZMod p, ∑ z : ZMod p, if f x-f z=h then 1 else (0:ℕ)) *
        (∑ v ∈ B, ∑ w ∈ B, if v-w=h then 1 else (0:ℕ))) + B.card^2
       ≤ p*B.card^2+p*B.card := Iff.rfl

example {p : ℕ} [NeZero p] (f : ZMod p → ZMod p) (B : Finset (ZMod p)) :
    (∀ h : ZMod p, h ≠ 0 → Function.Bijective (fun u => f (u+h)-f u)) →
    (∑ r : ZMod p, (∑ a ∈ (univ ×ˢ B : Finset (ZMod p × ZMod p)),
        if f a.1 - a.2 = r then 1 else (0:ℕ))^2) = (p-1)*B.card^2+p*B.card :=
  fun h => Scan.identity h B

example {p : ℕ} [NeZero p] (K : Finset ℕ) (L : ℕ) (f : ZMod p → ZMod p)
    (B : Finset (ZMod p)) (S : Finset (ZMod p × ZMod p))
    (x y : ZMod p × ZMod p → ℕ) :
    S ⊆ univ ×ˢ B →
    (∀ a ∈ S, x a ∈ K) →
    (∀ a ∈ S, y a ∈ K) →
    (∀ a ∈ S, x a < y a ∧ y a ≤ x a+p*L ∧ ∃ c q : ℕ,
      x a = c+a.2.val*L ∧ c+((f a.1).val+q*p)*L < y a ∧
        y a ≤ c+((f a.1).val+q*p)*L+L) →
    Set.InjOn x ↑S →
    (∀ a ∈ S, ∀ z ∈ K, x a < z → z ≤ x a+2*(p*L) → z=y a) →
    (K \ (S.image x ∪ S.image y)).card ≤ B.card →
    Frames K L f B S x y := Frames.mk

example (N : ℕ → ℕ) (A : Set ℕ) (L m : ℕ) :
    (0 < L ∧ 0 < m ∧ m+4 ≤ 2*L-1 ∧ ∀ᶠ k in atTop,
     ∃ (p : ℕ) (_ : NeZero p) (f : ZMod p → ZMod p)
       (B : Finset (ZMod p)) (S : Finset (ZMod p × ZMod p))
       (x y : ZMod p × ZMod p → ℕ),
       2*(k+m)+2 ≤ p ∧ p+2*(univ ×ˢ B \ S).card+2*m*(k+m) < (m+1)*B.card ∧
       Scan.regular f B ∧ Frames (marks A (N k)) L f B S x y) →
    Score.Fixed N A (2*L-1) m := Scan.score

example (N : ℕ → ℕ) (A : Set ℕ) (L : ℕ) :
    (4 ≤ L ∧ ∀ᶠ k : ℕ in atTop,
      ∃ (p : ℕ) (_ : Fact p.Prime) (B : Finset (ZMod p)) (S : Finset (ZMod p × ZMod p))
        (x y : ZMod p × ZMod p → ℕ), 16*k+40 ≤ p ∧ p = 2*B.card+1 ∧
        8*(univ ×ˢ B \ S).card ≤ p ∧
        Frames ((Finset.Iic (N k)).filter (· ∈ A)) L (fun u => u^2) B S x y) →
    Score.Fixed N A (2*L-1) 2 ∧ Aligned N A L 2 ∧
      ∀ z : ℤ, ∃ d ∈ D_A A, z ≤ d ∧ d < z+((3*L-1 : ℕ):ℤ) :=
  Scan.quadratic_sharp

example (N : ℕ → ℕ) (A : Set ℕ) (W m : ℕ) :
    Score.Fixed N A W m ↔
      0 < W ∧ 0 < m ∧ ∀ᶠ k in atTop, ∀ s < W,
      let x := profile (marks A (N k)) s W
      let C := W+2*m
      let b := ((range (k+m)).sup x+C-1)/C
      let T := ∑ i ∈ range (k+m), min b (x i)
      let E := ∑ i ∈ range (k+m), (min b (x i))^2
      C*((k+m)-m)*E + 2*k*m*T < C*T^2 := Iff.rfl

example (N : ℕ → ℕ) (A : Set ℕ) (L m : ℕ) :
    (0 < L ∧ 0 < m ∧ ∀ᶠ k in atTop, ∃ b,
      let x := profile (marks A (N k)) 0 L
      let T := ∑ i ∈ range (k+m), min b (x i)
      let E := ∑ i ∈ range (k+m), (min b (x i))^2
      ((k+m)-m)*E + 2*k*m*T < T^2) →
    Width A ((m+1)*L-1) := Aligned.width

example (N : ℕ → ℕ) (A : Set ℕ) (L m : ℕ) :
    Scanned N A L m → HasBoundedGaps (D_A A) := Scan.sufficient

example (L : ℕ) : 4 ≤ L → ∃ A : Set ℕ,
    Quadratic (design L).schedule A L ∧
    Score.Fixed (design L).schedule A (2*L-1) 2 ∧
    Width A (3*L-1) ∧ ∀ w < 3*L-1, ¬ Width A w := Scan.optimal L

example {L : ℕ} (C : Plan L) (R : Readout C) :
    4 ≤ L → Quadratic (fun k => C.J (k+1)) {n | ∃ k, n ∈ R.batch k} L :=
  R.realizes

example {L : ℕ} (C : Plan L) (r : ℕ) (g : ℕ → ℕ)
    (hg : ∀ i, 0 < g i ∧ g i ≤ L) {d : ℕ} :
    r*L < d → d ≤ (r+1)*L → (d:ℤ) ∉ D_A (blind C r g hg).sample :=
  missing_cell C r g hg


example (L : ℕ) :
    4 ≤ L → ∃ C : Plan L,
      (∀ R : Readout C,
        erdos_332.answer R.sample ∧
        Score.Fixed C.schedule R.sample (2*L-1) 2 ∧
        Width R.sample (3*L-1)) ∧
      (∀ r : ℕ, ∃ R : Readout C, ∀ d : ℕ, r*L < d →
        d ≤ (r+1)*L → (d:ℤ) ∉ D_A R.sample) ∧
      (∃ A : Set ℕ, Quadratic C.schedule A L ∧ Width A (3*L-1) ∧
        ∀ w < 3*L-1, ¬ Width A w) := Scan.application L

example {p : ℕ} [NeZero p] (r t : ZMod p) :
    autocorr ((Scan.mask p).image (fun x => x-r)) id t =
      autocorr (Scan.mask p) id t := same_echoes r t

example {L : ℕ} (C : Plan L) (R : Readout C) (k : ℕ) :
    R.batch k =
      (R.S k).image (Scan.first (C.J k) L) ∪
      (R.S k).image (fun a =>
        Scan.first (C.J k) L a + (a.1^2-a.2).val*L + R.j k a) := rfl

example (A : Set ℕ) :
    erdos_332.answer A ↔ ∃ L m, 0 < L ∧ 0 < m ∧ ∀ s < L, ∀ k : ℕ,
      ∃ N H b, Stage ((Finset.Iic N).filter (· ∈ A)) L m s k H b := Iff.rfl

example (S : Finset ℕ) (u : ℕ) :
    components S u =
      let V := S.biUnion fun i => Finset.Icc (2*i) (2*(i+u))
      (V.filter (fun t => t+1 ∉ V)).card := rfl

example (S : Finset ℕ) (L m s k H b : ℕ) :
    Stage S L m s k H b ↔
      let x := fun i : ℕ => components S (s+i*L)-components S (s+(i+1)*L)
      let y := fun i => min b (x i)
      let T := ∑ i ∈ Finset.range H, y i
      let E := ∑ i ∈ Finset.range H, (y i)^2
      k+m ≤ H ∧ (∀ i < H, x i ≤ (L+2*m)*b) ∧ (H-m)*E+2*k*m*T < T^2 := Iff.rfl


example (A : Set ℕ) (L m : ℕ) :
    Signal A L m →
      ∀ z : ℤ, ∃ d ∈ D_A A, z ≤ d ∧ d < z+(((m+1)*L-1 : ℕ) : ℤ) :=
  Signal.width

example {N : ℕ → ℕ} {A : Set ℕ} {L m : ℕ} :
    Scanned N A L m → Signal A L m := Scanned.toSignal

example {p : ℕ} [NeZero p] (A : Set ℕ) (J L : ℕ)
    (f : ZMod p → ZMod p) (B : Finset (ZMod p)) :
    blanks A J L f B =
      let X := fun a : ZMod p × ZMod p => J+1+4*(p*L)+
        (a.1.val*p+a.2.val)*(5*(p*L)+1)+a.2.val*L
      let S : Finset (ZMod p × ZMod p) := univ ×ˢ B
      (S.filter (fun a => X a ∉ A)).card +
      (S.filter (fun a => ¬ ∃ y ∈ A, X a < y ∧ y ≤ X a+p*L ∧ ∃ c q : ℕ,
        X a = c+a.2.val*L ∧ c+((f a.1).val+q*p)*L < y ∧
          y ≤ c+((f a.1).val+q*p)*L+L)).card := rfl

example (A : Set ℕ) (L m : ℕ) :
    Tally A L m ↔ 0 < L ∧ 0 < m ∧ ∀ n : ℕ, ∃ (J p : ℕ) (_ : NeZero p)
      (f : ZMod p → ZMod p) (B : Finset (ZMod p)),
      n ≤ J ∧ n ≤ p ∧ (p-m)*mixed f B < (p*B.card-blanks A J L f B)^2 := Iff.rfl

example (A : Set ℕ) (L m : ℕ) :
    Tally A L m → ∀ z : ℤ, ∃ d ∈ D_A A, z ≤ d ∧ d < z+(((m+1)*L-1 : ℕ) : ℤ) :=
  Tally.width

example {L : ℕ} (C : Plan L) (A : Set ℕ) :
    Columns C A ↔ ∀ n : ℕ, ∃ k ≥ n, ∃ B : Finset (ZMod (C.p k)), C.p k=2*B.card+1 ∧
      8*blanks A (C.J k) L (fun u => u^2) B ≤ C.p k := Iff.rfl

example {L : ℕ} (C : Plan L) (l : 0 < L) :
    (∀ A : Set ℕ, Columns C A → Width A (3*L-1)) ∧
    (∀ r : ℕ, ∃ A : Set ℕ, Columns C A ∧ ∀ d : ℕ, r*L < d →
      d ≤ (r+1)*L → (d:ℤ) ∉ D_A A) ∧
    (∃ A : Set ℕ, Columns C A ∧ ∀ w < 3*L-1, ¬ Width A w) :=
  column_law C l

end
end Erdos332

#print axioms Erdos332.Scan.count_total
#print axioms Erdos332.Scan.count_sq
#print axioms Erdos332.Scan.square_balanced
#print axioms Erdos332.Scan.off_diagonal
#print axioms Erdos332.Scan.paired
#print axioms Erdos332.Scan.total
#print axioms Erdos332.Scan.identity
#print axioms Erdos332.Scan.internal
#print axioms Erdos332.Scan.internal_flat
#print axioms Erdos332.Scan.delay
#print axioms Erdos332.Scan.inside
#print axioms Erdos332.Scan.fits
#print axioms Erdos332.Scan.pick_val
#print axioms Erdos332.Scan.pick_inj
#print axioms Erdos332.Scan.cost_bound
#print axioms Erdos332.Scan.cost_clip
#print axioms Erdos332.Scan.cost_drop
#print axioms Erdos332.Scan.balanced.regular_for
#print axioms Erdos332.Scan.variance_bound
#print axioms Erdos332.Scan.dispersion
#print axioms Erdos332.Scan.inject_sum
#print axioms Erdos332.Scan.fibre
#print axioms Erdos332.Scan.slippage
#print axioms Erdos332.Scan.spread
#print axioms Erdos332.Scan.reach
#print axioms Erdos332.Scan.Frames.capture
#print axioms Erdos332.Scan.Frames.peak
#print axioms Erdos332.Scan.passes
#print axioms Erdos332.Scan.score
#print axioms Erdos332.Scan.width
#print axioms Erdos332.Scan.sufficient
#print axioms Erdos332.Scan.quadratic_scan
#print axioms Erdos332.Scan.quadratic
#print axioms Erdos332.Scan.Frames.capture_aligned
#print axioms Erdos332.Scan.aligned
#print axioms Erdos332.Scan.Aligned.positive
#print axioms Erdos332.Scan.Aligned.windows
#print axioms Erdos332.Scan.Aligned.width
#print axioms Erdos332.Scan.quadratic_sharp
#print axioms Erdos332.Scan.rotate
#print axioms Erdos332.Scan.silent
#print axioms Erdos332.Scan.sweep_balanced
#print axioms Erdos332.Scan.mask_size
#print axioms Erdos332.Scan.same_size
#print axioms Erdos332.Scan.same_echoes
#print axioms Erdos332.Scan.dead
#print axioms Erdos332.Scan.before
#print axioms Erdos332.Scan.order
#print axioms Erdos332.Scan.addr_inj
#print axioms Erdos332.Scan.apart
#print axioms Erdos332.Scan.first_inj
#print axioms Erdos332.Scan.fits_frame
#print axioms Erdos332.Scan.stops
#print axioms Erdos332.Scan.clocked
#print axioms Erdos332.Scan.located
#print axioms Erdos332.Scan.region
#print axioms Erdos332.Scan.created
#print axioms Erdos332.Scan.Plan.rise
#print axioms Erdos332.Scan.Readout.where_is
#print axioms Erdos332.Scan.Readout.prefix
#print axioms Erdos332.Scan.Readout.realizes
#print axioms Erdos332.Scan.long_prime
#print axioms Erdos332.Scan.one_frame
#print axioms Erdos332.Scan.positive_shape
#print axioms Erdos332.Scan.missing_cell
#print axioms Erdos332.Scan.optimal
#print axioms Erdos332.Scan.meets
#print axioms Erdos332.Scan.application
#print axioms Erdos332.Scan.enough
#print axioms Erdos332.Scan.hits
#print axioms Erdos332.Scan.Signal.positive
#print axioms Erdos332.Scan.Signal.windows
#print axioms Erdos332.Scan.Signal.width
#print axioms Erdos332.Scan.by_margin
#print axioms Erdos332.Scan.Scanned.toSignal
#print axioms Erdos332.Scan.Tally.toSignal
#print axioms Erdos332.Scan.Tally.width
#print axioms Erdos332.Scan.Tally.sufficient
#print axioms Erdos332.Scan.Columns.tally
#print axioms Erdos332.Scan.Columns.width
#print axioms Erdos332.Scan.full_columns
#print axioms Erdos332.Scan.column_law

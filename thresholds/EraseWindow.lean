import EraseSpectrum

/-! If one common width is required, a single band obstructs every threshold below one half. -/
namespace Erdos332.Quota.Erase
open Finset
open scoped Classical
set_option autoImplicit false

variable {e : ℕ → ℕ} {a p q m : ℕ}

def commonWidth (A : Set ℕ) (p q m : ℕ) : Prop :=
  ∃ e, StrictMono e ∧ Set.range e ⊆ A ∧ ∀ X, above e p q X → exactWidth X m

theorem single_band (b : Band) (X : Finset ℕ) :
    ∃ Z ⊆ X, independent (Set.Ico b.D (b.D+b.W)) Z ∧
      b.P * X.card ≤ b.P * 2 * Z.card + X.card := by
  obtain ⟨t,_,ht⟩ := cheap_cut b X
  let Y := X.filter (fun x => ¬b.cut t x)
  have hc : colorable (Set.Ico b.D (b.D+b.W)) Y 2 := by
    refine ⟨fun x => paint 2 b.q (b.cell t x) 0,fun _ _ => paint_lt (by decide),?_⟩
    intro x h1 y h2 hxy hd
    have hh : b.near (y-x) := by
      obtain ⟨h,h'⟩ := hd
      exact ⟨by omega,by omega⟩
    dsimp only
    rw [b.near_cell (mem_filter.mp h1).2 (mem_filter.mp h2).2 hxy hh]
    exact paint_flip (by have := b.hq;omega) (by decide)
  obtain ⟨Z,hz,hi,hl⟩ := heavy_class (by decide : 0 < 2) hc
  refine ⟨Z,Subset.trans hz (filter_subset _ _),hi,?_⟩
  have he : (X.filter (b.cut t)).card + Y.card = X.card :=
    card_filter_add_card_filter_not _
  have h := Nat.mul_le_mul_left b.P hl
  have heq := congrArg (b.P * ·) he
  rw [Nat.mul_add] at heq
  rw [Nat.mul_assoc]
  omega

theorem window_fits (he : StrictMono e) (b : Band) (ha : a*2 < b.P) :
    fits e (rate a b.P) (Set.Ico b.D (b.D+b.W)) := by
  intro r j _
  refine ⟨0,fun n _ => ?_⟩
  obtain ⟨Z,hz,hi,hl⟩ := single_band b ((range n).image e)
  let I := (range n).filter (fun i => e i ∈ Z)
  have heq : I.image e = Z := by
    ext x
    constructor
    · intro hx
      obtain ⟨i,hi',rfl⟩ := mem_image.mp hx
      exact (mem_filter.mp hi').2
    intro hx
    obtain ⟨i,hi',rfl⟩ := mem_image.mp (hz hx)
    exact mem_image.mpr ⟨i,mem_filter.mpr ⟨hi',hx⟩,rfl⟩
  refine ⟨I,filter_subset _ _,fun _ h1 _ h2 hxy _ =>
    hi _ (mem_filter.mp h1).2 _ (mem_filter.mp h2).2 (he hxy),?_⟩
  have hh := budget (by decide : 0 < 2) ha hl
  rw [card_image_of_injective _ he.injective,card_range,← heq,card_image_of_injective _ he.injective] at hh
  have h : rate a b.P n ≤ I.card := Nat.div_le_of_le_mul hh
  exact le_trans (Nat.mul_le_mul_left _ h) (Nat.le_add_right _ _)

theorem no_common (he : StrictMono e) (hm : 0 < m) (hp : 2*p < q) :
    ∃ X : Set ℕ, X ⊆ Set.range e ∧ above e p q X ∧ ¬exactWidth X m := by
  have hq : 0 < q := by omega
  let b : Band := ⟨m,7*q,2,hm,by omega,by decide⟩
  have hp' : (7*p+3)*2 < b.P := by change (7*p+3)*2 < 7*q;omega
  have hd : 0 < b.D := by have := b.lp; have := b.dl; omega
  have pos : positive (Set.Ico b.D (b.D+b.W)) := fun d h => lt_of_lt_of_le hd h.1
  obtain ⟨X,hx,hf,ha⟩ := realize he pos (window_fits he b hp')
  refine ⟨X,hx,round_down (by decide : 0 < 7) hq hf,fun hn => ?_⟩
  obtain ⟨d,hD,hl,hr⟩ := (unsigned hm).mp hn b.D hd
  exact ha d ⟨hl,hr⟩ hD

end Erdos332.Quota.Erase

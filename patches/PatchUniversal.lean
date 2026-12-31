import PatchIslands

/-!
Arbitrary systems of two-hit demands. Each sample has its own shift,
which need only work once. There is no graph or digit restriction.
-/
namespace Erdos332.Patch
open Set
open scoped Classical
noncomputable section
set_option autoImplicit false

def thick (T : Set ℕ) := ∀ M : ℕ, ∃ t : ℕ, ∀ d : ℕ, t < d → d ≤ t+M → d ∈ T

def two (A : Set ℕ) (P : Set (Set ℕ)) :=
  ∀ F ∈ P, ∃ t : ℕ, ∃ x ∈ F, ∃ y ∈ F, x < y ∧ t+x ∈ A ∧ t+y ∈ A

def blocks (P : Set (Set ℕ)) (T : Set ℕ) (b : ℕ → ℕ) :=
  ∃ F ∈ P, ∀ x ∈ F, ∀ y ∈ F, x < y → y-x ∈ T ∧ b (y-x) < x

def joint {ι : Type} (A : ι → Set ℕ) : Set ℤ := {z | ∀ i, z ∈ D_A (A i)}

def missing {ι : Type} (A : ι → Set ℕ) (i : ι) := {d : ℕ | (d:ℤ) ∉ D_A (A i)}

def joined {ι : Type} (T : ι → Set ℕ) : Set ℕ := {d | ∃ i, d ∈ T i}

theorem obstruction {ι : Type} (A : ι → Set ℕ) :
    ¬ HasBoundedGaps (joint A) ↔ thick (joined (missing A)) := by
  constructor
  · intro hn M
    by_contra hb
    have pos (u : ℕ) : ∃ d ∈ joint A, (u:ℤ) < d ∧ d ≤ (u:ℤ)+M := by
      have hh := not_forall.mp (fun h => hb ⟨u,h⟩)
      obtain ⟨d,hd⟩ := hh
      push Not at hd
      have hd' : d ∉ joined (missing A) := hd.2.2
      exact ⟨(d:ℤ),fun i => Classical.byContradiction fun h => hd' ⟨i,h⟩,by omega,by omega⟩
    obtain ⟨d,hd,hl,hr⟩ := pos 0
    refine hn ⟨M,by omega,?_⟩
    intro z
    by_cases hz : 0 < z
    · obtain ⟨e,he,h1,h2⟩ := pos (z-1).toNat
      exact ⟨e,he,by omega,by omega⟩
    by_cases hh : 0 < z + M
    · exact ⟨0,fun i => zero_mem (hd i),by omega,hh⟩
    obtain ⟨e,he,h1,h2⟩ := pos (-z-M).toNat
    exact ⟨-e,fun i => flip _ _ (he i),by omega,by omega⟩
  rintro h ⟨M,_,hg⟩
  obtain ⟨t,ht⟩ := h M
  obtain ⟨d,hd,hl,hr⟩ := hg ((t:ℤ)+1)
  obtain ⟨i,hi⟩ := ht d.toNat (by omega) (by omega)
  exact hi (by rw [show (d.toNat:ℤ) = d by omega]; exact hd i)

theorem cutoffs (A : Set ℕ) : ∃ b : ℕ → ℕ, ∀ d : ℕ, (d:ℤ) ∉ D_A A →
    ∀ x ∈ A, x+d ∈ A → x ≤ b d := by
  have he (d : ℕ) : ∃ N : ℕ, (d:ℤ) ∉ D_A A → ∀ x ∈ A, x+d ∈ A → x ≤ N := by
    by_cases hh : (d:ℤ) ∈ D_A A
    · exact ⟨0,fun hn => (hn hh).elim⟩
    rw [mem_iff] at hh
    obtain ⟨N,hN⟩ := not_forall.mp hh
    refine ⟨N,fun _ x hx hd => ?_⟩
    by_contra! h
    exact hN ⟨_,_,hd,hx,by omega,by omega,by omega⟩
  exact Classical.axiomOfChoice he

theorem install {P : Set (Set ℕ)} {T : Set ℕ} {b : ℕ → ℕ} (h : ¬ blocks P T b) :
    two (islands T b) P := by
  intro F hf
  unfold blocks at h
  push Not at h
  obtain ⟨x,hx,y,hy,hl,hb⟩ := h F hf
  obtain ⟨a,ha,ha',ha''⟩ := put_pair b (by omega : 0 < y-x)
    (show y-x ∈ T → x ≤ b (y-x) from hb)
  refine ⟨a-x,x,hx,y,hy,hl,?_,?_⟩
  · rwa [show a-x+x=a by omega]
  rwa [show a-x+y=a+(y-x) by omega]

def law {ι : Type} (P : ι → Set (Set ℕ)) :=
  ∀ T : ι → Set ℕ, thick (joined T) → ∀ b : ι → ℕ → ℕ, ∃ i, blocks (P i) (T i) (b i)

theorem law_positive {ι : Type} {P : ι → Set (Set ℕ)} (h : law P)
    (A : ι → Set ℕ) (ha : ∀ i, two (A i) (P i)) : HasBoundedGaps (joint A) := by
  by_contra hb
  choose b cut using fun i => cutoffs (A i)
  obtain ⟨i,F,hf,g⟩ := h _ ((obstruction _).mp hb) b
  obtain ⟨t,x,hx,y,hy,hl,hx',hy'⟩ := ha i F hf
  obtain ⟨hm,hc⟩ := g x hx y hy hl
  have := cut i _ hm _ hx' (by rwa [show t+x+(y-x) = t+y by omega])
  omega

theorem law_counter {ι : Type} {P : ι → Set (Set ℕ)} (h : ¬ law P) :
    ∃ A : ι → Set ℕ, (∀ i, two (A i) (P i) ∧ BanachZero (A i)) ∧
      ¬HasBoundedGaps (joint A) := by
  unfold law at h
  push Not at h
  obtain ⟨T,ht,b,hb⟩ := h
  let A (i : ι) := islands (T i) (b i)
  refine ⟨A,fun i => ⟨install (hb i),islands_zero _ _⟩,(obstruction A).mpr ?_⟩
  intro M
  obtain ⟨t,hh⟩ := ht M
  refine ⟨t,fun d hd hl => ?_⟩
  obtain ⟨i,hi⟩ := hh d hd hl
  exact ⟨i,avoids _ (by omega) hi⟩

theorem universal {ι : Type} (P : ι → Set (Set ℕ)) :
    (∀ A : ι → Set ℕ, (∀ i, two (A i) (P i)) → HasBoundedGaps (joint A)) ↔ law P := by
  refine ⟨fun h => ?_,fun h => law_positive h⟩
  by_contra hb
  obtain ⟨A,ha,hg⟩ := law_counter hb
  exact hg (h A fun i => (ha i).1)

end
end Erdos332.Patch

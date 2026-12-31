import ProbeTernary
import ProbeDiagonal

/-! Common differences for an arbitrary collection of inputs. -/
namespace Erdos332.Probe
open Set Erdos332.Patch
open scoped Classical
noncomputable section
set_option autoImplicit false

def togetherTest {ι : Type} (A : ι → Set ℕ) (M : ℕ) :=
  ∀ F ∈ digitTests M, ∃ x ∈ F, ∃ y ∈ F, x < y ∧
    ∀ i, ∃ t : ℕ, t+x ∈ A i ∧ t+y ∈ A i

theorem joint_iff {ι : Type} (A : ι → Set ℕ) :
    HasBoundedGaps (joint A) ↔ ∃ M : ℕ, 0 < M ∧ togetherTest A M := by
  constructor
  · rintro ⟨M,hm,h⟩
    refine ⟨M,hm,?_⟩
    rintro F ⟨⟨_,_,d,_,hd⟩,_⟩
    obtain ⟨z,hz,h1,h2⟩ := h d
    let j := (z-d).toNat
    have he : z = ((d+j:ℕ):ℤ) := by unfold j; omega
    obtain ⟨p,x,hx,hy⟩ := hd j (by unfold j; omega)
    refine ⟨x,hx,_,hy,by omega,?_⟩
    intro i
    obtain ⟨a,b,ha,hb,_,hbx,hz'⟩ := (mem_iff _ _).mp (hz i) x
    exact ⟨b-x,by rwa [show b-x+x=b by omega],
      by rwa [show b-x+(x+(d+j))=a by omega]⟩
  rintro ⟨M,hm,h⟩
  by_contra hn
  let T := joined (missing A)
  have ht := (obstruction A).mp hn
  have limits : ∀ d ∈ T, ∃ N : ℕ, ∀ x > N,
      ¬∀ i, ∃ a : ℕ, a+x ∈ A i ∧ a+(x+d) ∈ A i := by
    rintro d ⟨i,hi⟩
    obtain ⟨b,hb⟩ := cutoffs (A i)
    refine ⟨b d,?_⟩
    intro x hx hh
    obtain ⟨a,ha,ha'⟩ := hh i
    have := hb d hi (a+x) ha (by rwa [Nat.add_assoc])
    omega
  choose! b hb using limits
  have hh := (exactly (digitTests M) (digit_finite hm)).mp (digit_succeeds hm) T ht
  obtain ⟨F,hF,hg⟩ := (span_iff (digit_finite hm) T).mpr hh b
  obtain ⟨x,hx,y,hy,l,hi⟩ := h F hF
  obtain ⟨hd,hb'⟩ := hg _ hx _ hy l
  exact hb _ hd x hb' (by rwa [show x+(y-x)=y by omega])

/-- The parameter need not bound gaps for the admitted input. -/
theorem arbitrary_gap (K : ℕ) :
    ∃ A : Set ℕ, BanachZero A ∧ two A (tests 2) ∧ ¬bound K A := by
  let L := K+2
  let T := Ico L (2*L)
  refine ⟨thin T,thin_zero _,?_,?_⟩
  · rintro F ⟨_,_,d,hd,h⟩
    have hex : ∃ x ∈ F, ∃ y ∈ F, x < y ∧ y-x ∉ T := by
      by_contra hn
      have ht : trapped T F := fun _ hx _ hy hl =>
        Classical.byContradiction fun hm => hn ⟨_,hx,_,hy,hl,hm⟩
      obtain ⟨_,x,hx,hx'⟩ := h 0 (by decide)
      obtain ⟨_,y,hy,hy'⟩ := h 1 (by decide)
      have hs : ∀ a ∈ F, ∀ b ∈ F, a < b → L ≤ b-a ∧ b-a < 2*L :=
        fun _ ha _ hb hl => ht _ ha _ hb hl
      have := hs _ hx _ hx' (by omega)
      rcases lt_trichotomy x y with he | he | he
      · have := hs _ hx _ hy he
        have := hs _ hx _ hy' (by omega)
        omega
      · have := hs _ hx' _ hy' (by omega)
        unfold L at *
        omega
      · have := hs _ hy _ hx he
        have := hs _ hy _ hx' (by omega)
        omega
    obtain ⟨x,hx,y,hy,hl,hn⟩ := hex
    obtain ⟨a,ha,ha',ha''⟩ := put_pair (fun _ => 0) (by omega : 0 < y-x)
      (show y-x ∈ T → x ≤ 0 from fun ht => (hn ht).elim)
    exact ⟨a-x,x,hx,y,hy,hl,by rw [show a-x+x=a by omega];exact ha',
      by rw [show a-x+y=a+(y-x) by omega];exact ha''⟩
  · intro h
    obtain ⟨s,hs,h1,h2⟩ := h L
    have he : s.toNat ∈ T := by
      rw [show T=Ico L (2*L) from rfl,mem_Ico]
      unfold L at *
      omega
    apply avoids (fun _ => 0) (by unfold L at *;omega : 0 < s.toNat) he
    rwa [show (s.toNat:ℤ)=s by omega]

end
end Erdos332.Probe

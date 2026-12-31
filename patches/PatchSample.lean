import PatchTransfer

/-!
The sampling rule looks at subsets of a FIXED size H. At each release
any H points can be tested, and only J hits at one nonnegative translate
are required. The shift may depend on the sample. No tail condition.
-/
namespace Erdos332.Patch
open Set
open scoped Classical
noncomputable section
set_option autoImplicit false

def hits (A F : Set ℕ) (t : ℕ) := {x | x ∈ F ∧ t+x ∈ A}

def samples (A : Set ℕ) (f : ℕ → Prop) (p : ℕ → ℕ) (H J : ℕ) : Prop :=
  ∀ d, f d → ∀ F ⊆ fan (p d) d, F.ncard = H → ∃ t, J ≤ (hits A F t).ncard

def lateSamples (A : Set ℕ) (q H J : ℕ) : Prop :=
  ∀ m, ∀ F ⊆ fan q m, F.ncard = H → ∀ N, ∃ t ≥ N, J ≤ (hits A F t).ncard

theorem fan_finite (q n : ℕ) : (fan q n).Finite :=
  (finite_Iio (3^n)).subset (fun _ hx => mem_Iio.mpr (by have := shortFan hx; omega))

theorem fan_expand {q m n x : ℕ} (h : x ∈ fan q m) (hm : m ≤ n) : x ∈ fan q n := by
  induction n, hm using Nat.le_induction with
  | base => exact h
  | succ n _ ih => exact ⟨_,ih,Or.inl rfl⟩

def shift (a : ℕ) (F : Set ℕ) := (fun x => a + x) '' F

theorem shift_size (a : ℕ) (F : Set ℕ) : (shift a F).ncard = F.ncard :=
  ncard_image_of_injective _ (fun _ _ h => Nat.add_left_cancel h)

theorem sample_late {A : Set ℕ} {f : ℕ → Prop} {p : ℕ → ℕ} {q H J : ℕ}
    (h : samples A f p H J) (hr : returns f p q) : lateSamples A q H J := by
  intro m F hF he N
  obtain ⟨d,hd,hf,hq⟩ := hr (m+q+N+1)
  cases d with
  | zero => omega
  | succ d =>
    have sub : shift (3^d) F ⊆ fan (p (d+1)) (d+1) := by
      rw [hq]
      rintro _ ⟨x,hx,rfl⟩
      exact ⟨x,fan_expand (hF hx) (by omega),Or.inr ⟨by omega,rfl⟩⟩
    obtain ⟨t,ht⟩ := h _ hf _ sub ((shift_size _ _).trans he)
    have hsub : hits A (shift (3^d) F) t ⊆ shift (3^d) (hits A F (t+3^d)) := by
      rintro _ ⟨⟨x,hx,rfl⟩,ha⟩
      exact ⟨x,⟨hx,by simpa only [Nat.add_assoc] using ha⟩,rfl⟩
    have hfin : (hits A F (t+3^d)).Finite :=
      ((fan_finite _ _).subset hF).subset fun _ hx => hx.1
    have := Nat.lt_pow_self (n := d) (by decide : 1 < 3)
    refine ⟨t+3^d,by omega,?_⟩
    exact ht.trans ((ncard_le_ncard hsub (hfin.image _)).trans (shift_size _ _).le)

theorem sample_full {A : Set ℕ} {f : ℕ → Prop} {p : ℕ → ℕ} {H J : ℕ}
    (h : contains A f p) (e : J ≤ H) : samples A f p H J := by
  intro d hd F hF he
  obtain ⟨t,ht⟩ := h d hd
  have hh : hits A F t = F := Subset.antisymm (fun _ hx => hx.1) fun _ hx => ⟨hx,ht _ (hF hx)⟩
  exact ⟨t,by rwa [hh,he]⟩

theorem sample_pair {A : Set ℕ} {q H J : ℕ} (h : lateSamples A q H J) (hj : 2 ≤ J)
    {m : ℕ} {F : Set ℕ} (hF : F ⊆ fan q m) (he : H ≤ F.ncard) :
    ∃ a ∈ F, ∃ b ∈ F, a ≠ b ∧ (a:ℤ)-b ∈ D_A A := by
  have hfin := (fan_finite _ _).subset hF
  obtain ⟨W,hw,hw'⟩ := Set.exists_subset_card_eq he
  let V := {z : ℤ | ∃ a ∈ F, ∃ b ∈ F, a ≠ b ∧ (a:ℤ)-b = z}
  have hv : V.Finite := by
    refine ((hfin.prod hfin).image (fun ab => (ab.1:ℤ) - ab.2)).subset ?_
    rintro z ⟨a,ha,b,hb,_,rfl⟩
    exact ⟨(a,b),⟨ha,hb⟩,rfl⟩
  by_contra hb
  have hlim : ∀ z ∈ V, ∃ N : ℕ, ∀ a b : ℕ, a ∈ A → b ∈ A → N ≤ a → N ≤ b →
      (a:ℤ) - b ≠ z := by
    rintro _ ⟨u,hu,v,hv,hne,rfl⟩
    have hno : (u:ℤ)-v ∉ D_A A := fun hg => hb ⟨u,hu,v,hv,hne,hg⟩
    rw [mem_iff] at hno
    exact not_forall.mp hno |>.imp fun _ h _ _ ha hb ha' hb' he =>
      h ⟨_,_,ha,hb,ha',hb',he⟩
  choose! cut hcut using hlim
  obtain ⟨N,hN⟩ := (hv.image cut).exists_le
  obtain ⟨t,ht,hh⟩ := h m W (hw.trans hF) hw' N
  have hwf : (hits A W t).Finite := (hfin.subset hw).subset fun _ hx => hx.1
  obtain ⟨u,⟨hu,hu'⟩,v,⟨hv,hv'⟩,hne⟩ :=
    (one_lt_ncard hwf).mp (show 1 < (hits A W t).ncard by omega)
  have hz : (u:ℤ)-v ∈ V := ⟨u,hw hu,v,hw hv,hne,rfl⟩
  have := hN _ (mem_image_of_mem cut hz)
  exact hcut _ hz _ _ hu' hv' (by omega) (by omega) (by omega)

end
end Erdos332.Patch

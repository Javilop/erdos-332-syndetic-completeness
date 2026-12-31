import FixProjection

/-! Classification of all classes closed under positive effective
projections. Even coverage just at full recurrence would suffice. -/
namespace Erdos332.Quota.Law.Fixed
open Nat.Partrec (Code)
set_option autoImplicit false

theorem singletons {f : ℕ → ℕ} (hf : Primrec f) (A : Set ℕ) :
    projection (f ⁻¹' A) A := by
  let b : Readout := fun p => contains p.2.2 (f p.1)
  have hc : Primrec b := pcontains.comp (Primrec.snd.comp Primrec.snd) (hf.comp Primrec.fst)
  refine ⟨b,hc,fun e => ⟨?_,?_⟩⟩
  · intro h
    refine ⟨0,[f e],?_,(contains_mem ..).mpr List.mem_cons_self⟩
    intro i hi
    have hh : i = f e := by simpa [asSet] using hi
    exact hh.symm ▸ (show f e ∈ A from h)
  rintro ⟨c,l,hl,hh⟩
  exact hl ((contains_mem ..).mp hh)

theorem preimage_nonhalting {A : Set ℕ} (h : REPred (fun n => n ∉ A)) :
    ∃ f : ℕ → ℕ, Primrec f ∧ A = f ⁻¹' nonhalting := by
  obtain ⟨q,hq⟩ := enumerator (A := Aᶜ) h
  let f (n : ℕ) := Encodable.encode (Code.comp q (Code.const n))
  have hf : Primrec f :=
    Primrec.encode.comp (Code.primrec₂_comp.comp (Primrec.const q) Code.primrec_const)
  refine ⟨f,hf,?_⟩
  ext n
  change n ∈ A ↔ ¬stops (f n)
  have he : Code.eval (Code.comp q (Code.const n)) 0 = Code.eval q n := by
    rw [Code.eval]
    change ((Code.const n).eval 0 >>= q.eval) = q.eval n
    rw [Code.eval_const]
    exact Part.bind_some n q.eval
  unfold stops f
  rw [Denumerable.ofNat_encode,he,hq,Set.mem_compl_iff,not_not]

abbrev Family := Set (Set ℕ)
def downward (C : Family) : Prop := ∀ A ∈ C, ∀ B, projection B A → B ∈ C

def capturable (C : Family) : Prop :=
  ∃ R : Rule, upward R ∧ localRule R ∧ reliable R ∧ effective R ∧
    ∀ A ∈ C, D_A A = Set.univ → ∃ p, often fun n => R p n A

def exactOn (C : Family) : Prop :=
  ∀ A ∈ C, ∀ m : ℕ, 0 < m →
    (scores row (tape A) m ↔ exactWidth A m) ∧
    (clears row (tape A) m ↔ exactWidth A m)

variable {C : Family}

theorem sufficient (hc : downward C) (h : nonhalting ∉ C) : exactOn C :=
  fun A ha _ hm => positive_exact (fun he => h (hc A ha _ he)) hm

theorem captures (h : exactOn C) : capturable C := by
  let E : Library := fun _ => row
  have hv : valid E := fun _ => fixed_rule
  have he : Computable₂ E := (prow.comp Primrec.snd).to₂.to_comp
  refine ⟨frozen E,frozen_up E,frozen_local E,frozen_safe hv,effective_frozen he,?_⟩
  intro A ha hA
  have hw : exactWidth A 1 := by
    intro z
    rw [hA]
    exact ⟨z,Set.mem_univ _,le_rfl,by omega⟩
  have hh := (h A ha 1 (by decide)).1.mpr hw
  refine ⟨Nat.pair 0 0,?_⟩
  simp only [frozen,(digits 0 0).1,(digits 0 0).2]
  exact hh

theorem obstruction (hc : downward C) (h : capturable C) : nonhalting ∉ C := by
  intro hn
  obtain ⟨R,hm,hl,hs,he,hR⟩ := h
  obtain ⟨A,hcA,hD,hf,_⟩ := co_re_obstruction hm hl hs he (Computable.const 0)
  obtain ⟨f,hg,hA⟩ := preimage_nonhalting hcA
  have ha : A ∈ C := hA.symm ▸ hc _ hn _ (singletons hg _)
  obtain ⟨p,hp⟩ := hR _ ha hD
  obtain ⟨N,hN⟩ := hf p
  obtain ⟨n,hl',hr⟩ := hp N
  exact hN _ hl' hr

theorem classification (hc : downward C) :
    (capturable C ↔ nonhalting ∉ C) ∧ (exactOn C ↔ nonhalting ∉ C) :=
  ⟨⟨obstruction hc,fun h => captures (sufficient hc h)⟩,
   ⟨fun h => obstruction hc (captures h),sufficient hc⟩⟩

end Erdos332.Quota.Law.Fixed

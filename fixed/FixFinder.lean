import FixPeriodic

/-! Dovetail a single enumeration to return any available witness.
Totality is only needed on successful inputs. -/
namespace Erdos332.Quota.Law.Fixed
open Nat.Partrec (Code)
open Nat.Partrec.Code
set_option autoImplicit false

theorem re_compose {U V : Type} [Primcodable U] [Primcodable V]
    {P : U → Prop} {f : V → U} (hp : REPred P) (hf : Computable f) :
    REPred (fun v => P (f v)) := by
  unfold REPred at hp ⊢
  exact hp.comp hf

theorem find_when {P : ℕ × ℕ → Prop} (hp : REPred P) :
    ∃ q : Code, ∀ n : ℕ, (∃ j, P (n,j)) → ∃ j ∈ eval q n, P (n,j) := by
  let A := {n | P (Nat.unpair n)}
  have ha : REPred (fun n => n ∈ A) := re_compose (P := P) (f := Nat.unpair) hp Primrec.unpair.to_comp
  obtain ⟨u,hu⟩ := enumerator ha
  let f (n r : ℕ) := approx u (left r) (Nat.pair n (right r))
  have hf : Primrec₂ f :=
    ((papprox u).comp (pleft.comp Primrec.snd)
      (Primrec₂.natPair.comp Primrec.fst (pright.comp Primrec.snd))).to₂
  let run (n : ℕ) := Nat.rfind (fun j => Part.some (f n j))
  have hrun : Partrec run := Partrec.rfind hf.to_comp.partrec₂
  have hh := hrun.map ((pright.to_comp.comp (Computable.snd (α := ℕ))).to₂)
  obtain ⟨q,hq⟩ := exists_code.mp (Partrec.nat_iff.mp hh)
  refine ⟨q,?_⟩
  rintro n ⟨j,hj⟩
  have he : Nat.pair n j ∈ A := by simpa [A] using hj
  obtain ⟨s,hs⟩ := eventually_right hu (Nat.pair n j)
  have hc : f n (Nat.pair s j) = true := by
    unfold f
    rw [(digits ..).1,(digits ..).2,hs s le_rfl]
    exact (tape_reads _ _).mpr he
  have hd : (run n).Dom :=
    Nat.rfind_dom.mpr ⟨Nat.pair s j,by simp [hc],fun {_} _ => trivial⟩
  let y := (run n).get hd
  have hy : y ∈ run n := Part.get_mem hd
  have hy' : f n y = true := (Part.mem_some_iff.mp (Nat.rfind_spec hy)).symm
  have hm := (tape_reads A _).mp (correct hu hy')
  refine ⟨right y,?_,?_⟩
  · rw [hq]
    exact Part.mem_map right hy
  simpa [A] using hm

end Erdos332.Quota.Law.Fixed

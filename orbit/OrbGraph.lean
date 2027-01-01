import OrbScale
namespace Erdos332.Orbit
open scoped Classical
set_option autoImplicit false

variable {a : Tape} {h m : ℕ} {V : Type} {E : V → V → Prop}

/-- A finite labelled graph certifies a scale. Allowed edges only have
    to preserve the overlap; they need not have appeared on the tape. -/
theorem graph_test [Fintype V] [Nonempty V] (f : V → Word h)
    (hc : connected E) (hd : ∀ x, ∃ n, f x = readAt a h n)
    (he : ∀ x y, E x y → edge (f x) (f y))
    (hm : demand E (fun x => f x 0) m) : test a h m := by
  obtain ⟨r,hr,_,z,hz⟩ := universal_cycle hc
  let b (x : V) := f x 0
  refine remove_cap.mpr ⟨r+r,by omega,b ∘ z,fun i => congrArg b (hz.1 i),
    ?_,(hz.equates hr b m).mp hm⟩
  have step (i : ℕ) (hi : i < h+1) (k : ℕ) :
      b (z (k+i)) = f (z k) ⟨i,hi⟩ := by
    induction i generalizing k with
    | zero => rfl
    | succ i ih =>
      rw [show k+(i+1)=k+1+i by omega,ih (by omega)]
      exact (he _ _ (hz.2.1 k) i (by omega)).symm
  intro j
  obtain ⟨n,hn⟩ := hd (z j)
  exact ⟨n,Eq.trans (funext fun i => step i.val i.isLt j) hn⟩

abbrev Vert {h : ℕ} (P : Word h → Prop) := {w : Word h // P w}
def stepIn {h : ℕ} (P : Word h → Prop) (x y : Vert P) := edge x.val y.val
def mark {h : ℕ} {P : Word h → Prop} (x : Vert P) := x.val 0

/-- One strongly connected subgraph, not a union of unrelated components. -/
theorem graph_iff :
    test a h m ↔ ∃ P : Word h → Prop, Nonempty (Vert P) ∧
      (∀ w, P w → ∃ n, w = readAt a h n) ∧ connected (stepIn P) ∧ demand (stepIn P) mark m := by
  constructor
  · intro ht
    obtain ⟨p,hp,u,hu,hl,hc⟩ := remove_cap.mp ht
    let s := readAt u h
    obtain ⟨k,hk⟩ := eventually_core s
    refine ⟨recurrent s,⟨⟨s k,hk k le_rfl⟩⟩,?_,core_connected (word_path u h),?_⟩
    · intro w hw
      obtain ⟨n,_,hn⟩ := hw 0
      obtain ⟨t,ht'⟩ := hl n
      exact ⟨t,hn.symm.trans ht'⟩
    have e : bit {i : ℕ | u i = true} = u := by funext j; simp [bit]
    have hd := core_demand h (periodic_width hp hu hc)
    rw [e] at hd
    exact hd
  rintro ⟨P,hP,hd,hc,hm⟩
  exact graph_test (fun v : Vert P => v.val) hc (fun v => hd _ v.property)
    (fun _ _ hxy => hxy) hm

end Erdos332.Orbit

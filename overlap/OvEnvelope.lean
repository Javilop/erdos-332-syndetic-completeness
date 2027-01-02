import OvReach

/-! Finite prefix tests describe the upward closure of all attainable profiles. -/
namespace Erdos332.Reach
open Set
noncomputable section
open scoped Classical
set_option autoImplicit false

def stage (F : Set Tape) (n : ℕ) : Set Tape :=
  {x | ∃ y ∈ F, ∀ d ∈ spectrum y, d.natAbs ≤ n → window (ones x) 1 n d}

theorem stage_open (F : Set Tape) (n : ℕ) : IsOpen (stage F n) := by
  rw [isOpen_iff_forall_mem_open]
  rintro x ⟨y,hy,hw⟩
  let T := {d : ℤ | d ∈ spectrum y ∧ d.natAbs ≤ n}
  have ht : T.Finite := (finite_Icc (-(n:ℤ)) n).subset (fun d hd => by
    have := hd.2
    exact ⟨by omega,by omega⟩)
  refine ⟨⋂ d ∈ T, {w : Tape | window (ones w) 1 n d},?_,
    ht.isOpen_biInter (fun d _ => window_open _ _ d),?_⟩
  · intro w hw'
    exact ⟨y,hy,fun d hd hn => mem_iInter₂.mp hw' d ⟨hd,hn⟩⟩
  · exact mem_iInter₂.mpr fun d hd => hw d hd.1 hd.2

theorem envelope_simple (F : Set Tape) : simple (envelope F) := by
  refine ⟨stage F,stage_open F,?_⟩
  ext x
  rw [mem_iInter]
  constructor
  · intro hx n
    obtain ⟨y,hy,hs⟩ := hx n
    refine ⟨y,hy,fun d hd hn => ?_⟩
    obtain ⟨a,b,ha,hb,h₁,h₂,he⟩ := (mem_iff _ _).mp (hs d hd hn) n
    exact ⟨a,b,ha,hb,h₁,h₂,by omega,by omega⟩
  · intro hx n
    obtain ⟨B,hB⟩ := finite_tail x (spectrum x) n (fun _ h _ => h)
    obtain ⟨y,hy,h⟩ := hx (n+B)
    refine ⟨y,hy,fun d hd hn => ?_⟩
    obtain ⟨a,b,ha,hb,h₁,h₂,lo,hi⟩ := h d hd (by omega)
    have he : (a:ℤ)-b = d := by omega
    rw [← he]
    exact hB a b ha hb (by omega) (by omega) (by rwa [he])

theorem sufficient {F : Set Tape} (hp : possible F) :
    ∃ P : Set Tape, F ⊆ P ∧ stable P ∧ simple P ∧ P ⊆ locus := by
  refine ⟨envelope F,?_,envelope_stable F,envelope_simple F,fun x hx => hp _ hx⟩
  exact fun x hx _ => ⟨x,hx,fun _ hd _ => hd⟩

end
end Erdos332.Reach

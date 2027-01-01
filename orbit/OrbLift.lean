import OrbExtract
namespace Erdos332.Orbit
open scoped Classical
set_option autoImplicit false

variable {A : Set ℕ} {u : Tape} {p t m h : ℕ}

/-- An ordinary block, with no late-occurrence condition, is enough.
    Take it ending at the second one, not beginning at the first one. -/
theorem late_pair (hp : 0 < p) (hu : repeats u p) (hl : legal (bit A) u h)
    (hc : covers u p m) (N t : ℕ) (hh : N+t+m ≤ h) :
    ∃ d, t ≤ d ∧ d < t+m ∧ ∃ x ≥ N, x ∈ A ∧ x+d ∈ A := by
  obtain ⟨d,h1,h2,i,hi,hi'⟩ := hc.every hp hu t
  let k := i+p*h
  have hk : h ≤ k := by
    have : 1*h ≤ p*h := Nat.mul_le_mul_right h hp
    simp only [one_mul] at this
    unfold k
    omega
  have eq : u k = true := (hu.many i h).trans hi
  have eq' : u (k+d) = true := by
    rw [show k+d=i+d+p*h by unfold k; omega,hu.many,hi']
  obtain ⟨n,he⟩ := hl (k+d-h)
  refine ⟨d,h1,h2,n+(h-d),by omega,?_,?_⟩
  · have e := congrFun he ⟨h-d,by omega⟩
    change u (k+d-h+(h-d)) = bit A (n+(h-d)) at e
    rw [show k+d-h+(h-d)=k by omega,eq] at e
    exact bit_true.mp e.symm
  have e := congrFun he ⟨h,by omega⟩
  change u (k+d-h+h) = bit A (n+h) at e
  rw [show k+d-h+h=k+d by omega,eq'] at e
  rw [show n+(h-d)+d=n+h by omega]
  exact bit_true.mp e.symm

theorem pigeon (hh : ∀ N : ℕ, ∃ d, t ≤ d ∧ d < t+m ∧ ∃ x ≥ N, x ∈ A ∧ x+d ∈ A) :
    ∃ d : ℕ, (d : ℤ) ∈ D_A A ∧ t ≤ d ∧ d < t+m := by
  by_contra hn
  have stops (d : ℕ) : ∃ N : ℕ, t ≤ d → d < t+m → ∀ x ≥ N, x ∈ A → x+d ∉ A := by
    by_contra no
    push Not at no
    obtain ⟨ht,hm,_⟩ := no 0
    apply hn
    refine ⟨d,(mem_iff _ _).mpr ?_,ht,hm⟩
    intro N
    obtain ⟨_,_,x,hx,hX,hY⟩ := no N
    exact ⟨x+d,x,hY,hX,by omega,hx,by omega⟩
  choose b hb using stops
  obtain ⟨d,hd,he,x,hx,hX,hY⟩ := hh ((Finset.range (t+m)).sup b)
  exact hb d hd he x ((Finset.le_sup (f:=b) (Finset.mem_range.mpr he)).trans hx) hX hY

theorem unsigned (hh : ∀ t : ℕ, ∃ d : ℕ, (d : ℤ) ∈ D_A A ∧ t ≤ d ∧ d < t+m) :
    width A m := by
  intro t
  by_cases ht : 0 ≤ t
  · obtain ⟨d,hd,hl,hr⟩ := hh t.toNat
    exact ⟨d,hd,by omega,by omega⟩
  by_cases he : t+(m:ℤ) ≤ 0
  · obtain ⟨d,hd,hl,hr⟩ := hh (1-t-m).toNat
    refine ⟨-d,(mem_iff _ _).mpr ?_,by omega,by omega⟩
    intro N
    obtain ⟨x,y,hx,hy,hX,hY,hd'⟩ := (mem_iff _ _).mp hd N
    exact ⟨y,x,hy,hx,hY,hX,by omega⟩
  obtain ⟨d,hd,_⟩ := hh 0
  refine ⟨0,(mem_iff _ _).mpr ?_,by omega,by omega⟩
  intro N
  obtain ⟨x,_,hx,_,hX,_,_⟩ := (mem_iff _ _).mp hd N
  exact ⟨x,x,hx,hx,hX,hX,by omega⟩

/-- Even cofinally many scales and no cap on the periods suffice. -/
theorem of_cofinal (hh : ∀ H : ℕ, ∃ h ≥ H, ∃ p, 0 < p ∧ ∃ u : Tape,
    repeats u p ∧ legal (bit A) u h ∧ covers u p m) : width A m := by
  apply unsigned
  intro t
  apply pigeon
  intro N
  obtain ⟨_,hH,_,hp,_,hu,hl,hc⟩ := hh (N+t+m)
  exact late_pair hp hu hl hc N t hH

end Erdos332.Orbit

import MixOctal

/-! Each component has the same signed and recurrent differences for every directive. -/
namespace Erdos332.DigitUnion
open Erdos332.Radix
open Erdos332.Orbit hiding circle
set_option autoImplicit false

namespace Octal
variable (w v : ℕ → Bool)

set_option maxHeartbeats 1300000 in
theorem transport (s t i : Bool) :
    ∀ a ∈ (level s).E i, ∀ b ∈ (level s).E i,
      ∃ c ∈ (level t).E i, ∃ d ∈ (level t).E i, a+d=b+c := by
  cases s <;> cases t <;> cases i <;> decide

theorem powers (n : ℕ) : (pair w).P n = 8^n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Family.P,ih,pow_succ];rfl

theorem move (i : Bool) (n : ℕ) {x y : ℕ}
    (hx : x ∈ ((pair w).part i).tile n) (hy : y ∈ ((pair w).part i).tile n) :
    ∃ a ∈ ((pair v).part i).tile n, ∃ b ∈ ((pair v).part i).tile n, x+b=y+a := by
  induction n generalizing x y with
  | zero =>
    change x=0 at hx
    change y=0 at hy
    exact ⟨0,rfl,0,rfl,by omega⟩
  | succ n ih =>
    rw [(pair w).grow_tile] at hx hy
    obtain ⟨e,he,a,ha,rfl⟩ := hx
    obtain ⟨g,hg,b,hb,rfl⟩ := hy
    obtain ⟨c,hc,d,hd,heq⟩ := transport (w n) (v n) i e he g hg
    obtain ⟨p,hp,q,hq,hpq⟩ := ih ha hb
    rw [(pair v).grow_tile]
    refine ⟨_,⟨c,hc,p,hp,rfl⟩,_,⟨d,hd,q,hq,rfl⟩,?_⟩
    have hh := congrArg (fun x => 8^n*x) heq
    simp only [Nat.mul_add] at hh
    rw [powers,powers]
    omega

theorem transfer (i : Bool) {z : ℤ} (h : (pair w).diff i i z) : (pair v).diff i i z := by
  obtain ⟨x,hx,y,hy,he⟩ := h
  have hn := ((pair w).part i).size_gt (x+y)
  obtain ⟨a,ha,b,hb,hq⟩ := move w v i (x+y)
    ((((pair w).part i).initial (n:=x+y) (x:=x) (by omega)).mp hx) ((((pair w).part i).initial (n:=x+y) (x:=y) (by omega)).mp hy)
  exact ⟨a,((pair v).part i).tile_in _ ha,b,((pair v).part i).tile_in _ hb,by omega⟩

theorem same_pure (i : Bool) (z : ℤ) :
    (pair w).diff i i z ↔ (pair v).diff i i z :=
  ⟨transfer w v i, transfer v w i⟩

theorem live_self (i : Bool) : (pair w).live i i := by
  rw [pair,signal]
  exact fun n => ⟨n,le_rfl, (table (w n) i i).2.2.mpr (Or.inl rfl)⟩

theorem finite_switches (h : ¬ Often (fun n => w n=true)) (z : ℤ) :
    z ∈ D_A (pair w).numbers ↔ ∃ i, (pair v).diff i i z := by
  rw [(pair w).decomposition (thin w)]
  constructor
  · rintro ⟨i,j,hij,hd⟩
    have he : i=j := by
      by_contra hn
      apply h
      intro n
      obtain ⟨t,ht,ha⟩ := hij n
      exact ⟨t,ht,((table (w t) i j).2.2.mp ((hit_spec (level ∘ w) i j t).mp ha)).resolve_left hn⟩
    subst j
    exact ⟨i,transfer w v i hd⟩
  rintro ⟨i,hd⟩
  exact ⟨i,i,live_self w i,transfer v w i hd⟩

end Octal

end Erdos332.DigitUnion

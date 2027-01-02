import ReturnCuts

/-! The budget of a passing overlay cannot be smaller than its delay.
If C < h, a close neighbour uses up both channels. -/
namespace Erdos332.Returns
open Set Interlock Filter
set_option autoImplicit false

variable {S T X Y : Set ℕ} {h C N L x y : ℕ}

theorem lone (s : UniqueAt S N L) (t : UniqueAt T N L) (hh : C < h)
    (room : 4*h+3*C ≤ L) (sx : x ∈ Overlay S T h) (sy : y ∈ Overlay S T h)
    (lx : N+h ≤ x) (ly : N+h ≤ y) (gap : x+h+C < y ∨ y+h+C < x)
    (xy : x ≤ y+2*h+2*C) (yx : y ≤ x+2*h+2*C) :
    ∀ z ∈ Overlay S T h, N+h ≤ z → z ≤ x+C → x ≤ z+C → x=z := by
  intro z sz l u v
  rcases sx with ⟨p,hp,r⟩|tx <;> rcases sz with ⟨q,hq,e⟩|tz
  · have := s p hp q hq (by omega) (by omega) (by omega) (by omega)
    omega
  · rcases sy with ⟨b,hb,w⟩|ty
    · have := s p hp b hb (by omega) (by omega) (by omega) (by omega)
      omega
    · have := t z tz y ty (by omega) (by omega) (by omega) (by omega)
      omega
  · rcases sy with ⟨b,hb,w⟩|ty
    · have := s q hq b hb (by omega) (by omega) (by omega) (by omega)
      omega
    · have := t x tx y ty (by omega) (by omega) (by omega) (by omega)
      omega
  exact t x tx z tz (by omega) (by omega) (by omega) (by omega)

theorem no_short (s : UniqueAt S N L) (t : UniqueAt T N L) (hh : C < h)
    (room : 4*h+3*C ≤ L) (sub : X ⊆ Overlay S T h) (late : ∀ i ∈ X, N+h ≤ i)
    (mx : x ∈ X) (sy : y ∈ Overlay S T h) (ly : N+h ≤ y)
    (gap : x+h+C < y ∨ y+h+C < x) (xy : x ≤ y+2*h+2*C) (yx : y ≤ x+2*h+2*C) :
    ¬ NextTo X x x C := by
  rintro ⟨z,hz,g⟩
  have := lone s t hh room (sub mx) sy (late x mx) ly gap xy yx
    z (sub hz) (late z hz) (by omega) (by omega)
  omega

theorem budget (s : Far S) (t : Far T) (hc : 0 < C) (g : Grow (Overlay S T h) C) :
    h ≤ C := by
  by_contra! hh
  let L := 4*h+3*C
  obtain ⟨n,hs,ht⟩ := ((s.at_scale L).and (t.at_scale L)).exists
  obtain ⟨r,lr,b⟩ := g (n+2*h+C+1)
  have cut := b.restrict (Subset.refl _) (by omega : n+h ≤ n+2*h+C+1)
  suffices ∀ i, Reach (Overlay S T h) C (n+h) i → i ≤ h+C from by
    have := this r cut
    omega
  intro i e
  induction e with
  | start => omega
  | @push u v _ step ih =>
    by_contra! high
    obtain ⟨X,Y,fx,fy,sx,sy,l,k,m,⟨a,ma,b',mb,op⟩,⟨c,mc,d,md,cl⟩⟩ := step
    obtain ⟨x,hx,y,hy,lo,hi⟩ := m.finite_hit (z:=(h:ℤ)+C+1) fx fy ma mc mb md
      (by omega) (by omega)
    have out : Out X x x ∨ Out Y y y := by
      by_cases eq : a=x
      · exact Or.inr ⟨b',mb,by omega⟩
      exact Or.inl ⟨a,ma,by omega⟩
    have near := m x x y y ⟨hx,hx,le_rfl⟩ ⟨hy,hy,le_rfl⟩ out
    simp only [Nat.sub_self,zero_add] at near
    rcases near with p|p
    · exact no_short hs ht hh le_rfl sx l hx (sy hy) (k y hy)
        (by omega) (by omega) (by omega) p
    · exact no_short hs ht hh le_rfl sy k hy (sx hx) (l x hx)
        (by omega) (by omega) (by omega) p

end Erdos332.Returns

import ReturnFence

/-! Exact classification. Both delays are tested by membership in the
unmodified INTERLOCK rule, with an arbitrary budget on the reverse implication. -/
namespace Erdos332.Returns
open Interlock Set Filter
set_option autoImplicit false
variable {S T : Set ℕ} {h C N r L v w : ℕ}

theorem force_channel (hc : 0 < C) (large : 3*h+C < r) (room : r+4*h+3*C ≤ L)
    (s : UniqueAt S N L) (u : UniqueAt T N L)
    (step : Step (Overlay S T h) C (N+h) v w) (vr : v ≤ r) (rw' : r < w) :
    Channel S T h r N := by
  obtain ⟨X,Y,fx,fy,sx,sy,l,k,m,⟨a,ma,b,mb,op⟩,⟨c,mc,d,md,cl⟩⟩ := step
  obtain ⟨x,hx,y,hy,low,top⟩ := m.finite_hit (z:=(r:ℤ)+1) fx fy ma mc mb md
    (by omega) (by omega)
  have nx := l x hx
  have ny := k y hy
  rcases sx hx with ⟨p,hp,e⟩|tx <;> rcases sy hy with ⟨q,hq,f⟩|ty
  · have := s p hp q hq (by omega) (by omega) (by omega) (by omega)
    omega
  · have np : N ≤ p := by omega
    obtain ⟨lf,rt⟩ := fences (h:=h) (C:=C) s u hp ty np (by omega) (by omega) (by omega)
    obtain ⟨lx,ly⟩ := trapped m fx fy sx sy l k ⟨x,hx,by omega⟩
      ⟨y,hy,le_rfl,le_rfl⟩ lf rt
    have := lx a ma
    have := lx c mc
    have := ly b mb
    have := ly d md
    exact ⟨p,hp,y,ty,np,by omega,Or.inr (by omega)⟩
  · have nq : N ≤ q := by omega
    obtain ⟨lf,rt⟩ := fences (h:=h) (C:=C) s u hq tx nq (by omega) (by omega) (by omega)
    obtain ⟨lx,ly⟩ := trapped m fx fy sx sy l k ⟨x,hx,le_rfl,le_rfl⟩
      ⟨y,hy,by omega⟩ rt lf
    have := lx a ma
    have := lx c mc
    have := ly b mb
    have := ly d md
    exact ⟨q,hq,x,tx,nq,by omega,Or.inl (by omega)⟩
  · have := u x tx y ty (by omega) (by omega) (by omega) (by omega)
    omega

theorem cuts (s : Far S) (t : Far T) (g : Test (Overlay S T h)) : OpenCuts S T h := by
  obtain ⟨C,hc,g⟩ := g
  filter_upwards [eventually_gt_atTop (3*h+C)] with r l
  intro M
  let L := r+4*h+3*C
  obtain ⟨N,⟨us,ut⟩,mn⟩ := (((s.at_scale L).and (t.at_scale L)).and
    (eventually_ge_atTop M)).exists
  obtain ⟨j,hj,b⟩ := g (N+h+r+1)
  have br := b.restrict (Subset.refl _) (by omega : N+h ≤ N+h+r+1)
  have crossed : ∀ i, Reach (Overlay S T h) C (N+h) i → r < i → Channel S T h r N := by
    intro i hi
    induction hi with
    | start => omega
    | @push v w prev step ih =>
      intro rw'
      rcases le_or_gt v r with vr|vr
      · exact force_channel hc l le_rfl us ut step vr rw'
      exact ih vr
  obtain ⟨p,hp,q,hq,a,b',st⟩ := crossed j br (by omega)
  exact ⟨p,hp,q,hq,mn.trans a,mn.trans b',st⟩

theorem two_channel_iff (s : Far S) (t : Far T) (h : ℕ) :
    Test (Overlay S T h) ↔ OpenCuts S T h :=
  ⟨cuts s t,OpenCuts.test⟩

end Erdos332.Returns

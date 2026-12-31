import SignalPaths

/-! The exact threshold for paths with unit steps. The half-step at the
start when M is even saves the last quarter in the variance budget. -/
namespace Erdos332.Signal

set_option autoImplicit false

theorem upper_cut {A : Set ℕ} {M p q : ℕ} (hc : p < q*(M+1)^2)
    (h : reaches A p q) : width A M := by
  apply width_of_abundant (K:=2*q*(M+1)^2)
  intro b N
  obtain ⟨xs,hn,h1,h2⟩ := crossing h (N+2*b+M+1) (2*b+M+1) (by omega)
  exact ⟨xs,hn.1,hn.2.1,lt_of_le_of_lt (by omega) hn.2.2.1,crossing_mass hc hn _ rfl h1 h2⟩

theorem width_of_connected {A : Set ℕ} {M : ℕ} (h : connected A M) : width A M :=
  upper_cut (p:=M^2) (q:=1) (by rw [one_mul]; exact Nat.pow_lt_pow_left (by omega) (by decide)) h

def mark (M i : ℕ) := if M%2 = 0 then 2*i-1 else 2*i

theorem make_node {A : Set ℕ} {M : ℕ} (hp : 0 < M) (h : width A M) (N i : ℕ) :
    ∃ xs : List ℕ, node A M N xs ∧ 2*X xs = mark M i * xs.length := by
  let j := mark M i
  obtain ⟨u,v,hu,hv,ha,hb,hc⟩ := bracket h j
  obtain ⟨xs,hs,hm,hl,hr,hj,he⟩ := mixture hu hv ha hb N
  have hc' : (2*v-j)+(j-2*u) ≤ 2*M := by omega
  have hv' : (2*v-j)*(j-2*u)+1 ≤ M^2 := by
    apply (variance_bound hc').2
    unfold j mark
    split <;> omega
  obtain ⟨hx,hy⟩ := moments hs
  have hz : rise xs = xs.length + 2*(scan xs.length xs).length := (first_two hs).1
  have hx' : 2*X xs = j*xs.length := by omega
  refine ⟨xs,⟨hs,hm,hl,by omega,?_⟩,hx'⟩
  have hE : 4*Y xs = (j^2+(2*v-j)*(j-2*u))*xs.length := by omega
  have hmt := Nat.mul_le_mul_right (xs.length^2) hv'
  have hsq := congrArg (fun x : ℕ => x^2) hx'
  rw [hE,one_mul,one_mul]
  linarith only [hmt,hsq]

theorem adjacent {x y : List ℕ} {j k : ℕ}
    (hx : 2*X x = j*x.length) (hy : 2*X y = k*y.length)
    (h1 : j ≤ k) (h2 : k ≤ j+2) : step x y := by
  have ha := congrArg (fun z : ℕ => z*y.length) hx
  have hb := congrArg (fun z : ℕ => z*x.length) hy
  constructor
  · linarith only [ha,hb,Nat.mul_le_mul_right (x.length*y.length) h1]
  · linarith only [ha,hb,Nat.mul_le_mul_right (x.length*y.length) h2]

theorem path_of_width {A : Set ℕ} {M : ℕ} (hp : 0 < M) (h : width A M) (N : ℕ) :
    ∃ f : ℕ → List ℕ, (∀ i, node A M N (f i)) ∧ X (f 0) = 0 ∧
      N * (f (N+1)).length ≤ X (f (N+1)) ∧ ∀ i, step (f i) (f (i+1)) := by
  choose f hf using make_node hp h N
  refine ⟨f,fun i => (hf i).1,?_,?_,?_⟩
  · have hh := (hf 0).2
    simpa [show mark M 0 = 0 by unfold mark;split <;> omega] using hh
  · have hh : 2*N ≤ mark M (N+1) := by unfold mark; split <;> omega
    linarith only [(hf (N+1)).2,Nat.mul_le_mul_right (f (N+1)).length hh]
  · intro i
    exact adjacent (hf i).2 (hf (i+1)).2
      (by unfold mark; split <;> omega) (by unfold mark; split <;> omega)

theorem sharp {A : Set ℕ} {M : ℕ} (hp : 0 < M) : connected A M ↔ width A M := by
  refine ⟨width_of_connected,fun h N => ?_⟩
  obtain ⟨f,hf,h0,hk,hs⟩ := path_of_width hp h N
  exact ⟨N+1,f,fun i _ => hf i,h0,hk,fun i _ => hs i⟩

def erdos_332.answer (A : Set ℕ) : Prop := ∃ M : ℕ, 0 < M ∧ connected A M

theorem all_sets (A : Set ℕ) : erdos_332.answer A ↔ HasBoundedGaps (D_A A) := by
  constructor
  · rintro ⟨M,hp,hh⟩
    exact ⟨M,hp,(sharp hp).mp hh⟩
  · rintro ⟨M,hp,hh⟩
    exact ⟨M,hp,(sharp hp).mpr hh⟩

theorem erdos_332 (A : Set ℕ) : erdos_332.answer A → HasBoundedGaps (D_A A) :=
  (all_sets A).mp

end Erdos332.Signal

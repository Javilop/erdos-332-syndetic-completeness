import CountWords

/-! Any representation contains the prescribed positive and negative digits.
The extra contribution is the same on both sides, coordinate by coordinate. -/
namespace Erdos332.Counts
open Set Erdos332.Patch Erdos332.Probe
open scoped Classical
noncomputable section
set_option autoImplicit false

variable {ι : Type} {c : ℕ → ι} {d a b : ℕ} {u v p q : Vec ι} {z : ℤ}

theorem Rep.force (h : Rep c d z p q) (ha : word c d a u) (hb : word c d b v)
    (e : (a:ℤ)-b=z) : ∃ t, u=p+t ∧ v=q+t := by
  induction h generalizing a b u v with
  | empty =>
    simp [word] at ha hb
    exact ⟨0,by simp [ha.2],by simp [hb.2]⟩
  | @keep k t P Q h ih =>
    obtain ⟨x,i,hx,f⟩ := ha
    obtain ⟨y,j,hy,g⟩ := hb
    have := shortFan (inFan hx)
    have := shortFan (inFan hy)
    have := h.short
    rcases f with ⟨ea,eu⟩|⟨ea,eu⟩ <;> rcases g with ⟨eb,ev⟩|⟨eb,ev⟩
    · rw [eu,ev]
      exact ih hx hy (by omega)
    · omega
    · omega
    · obtain ⟨w,hi,hj⟩ := ih hx hy (by omega)
      exact ⟨w+unitAt (c k),by rw [eu,hi,add_assoc],by rw [ev,hj,add_assoc]⟩
  | @plus k t P Q h ih =>
    obtain ⟨x,i,hx,f⟩ := ha
    obtain ⟨y,j,hy,g⟩ := hb
    have := shortFan (inFan hx)
    have := shortFan (inFan hy)
    have := h.short
    rcases f with ⟨ea,eu⟩|⟨ea,eu⟩ <;> rcases g with ⟨eb,ev⟩|⟨eb,ev⟩
    · omega
    · omega
    · obtain ⟨w,hi,hj⟩ := ih hx hy (by omega)
      exact ⟨w,by rw [eu,hi,add_right_comm],by rw [ev,hj]⟩
    · omega
  | @minus k t P Q h ih =>
    obtain ⟨x,i,hx,f⟩ := ha
    obtain ⟨y,j,hy,g⟩ := hb
    have := shortFan (inFan hx)
    have := shortFan (inFan hy)
    have := h.short
    rcases f with ⟨ea,eu⟩|⟨ea,eu⟩ <;> rcases g with ⟨eb,ev⟩|⟨eb,ev⟩
    · omega
    · obtain ⟨w,hi,hj⟩ := ih hx hy (by omega)
      exact ⟨w,by rw [eu,hi],by rw [ev,hj,add_right_comm]⟩
    · omega
    · omega

def ordinary (A : Set ℕ) : Set ℤ := {s | ∃ x ∈ A, ∃ y ∈ A, (x:ℤ)-y=s}

theorem Rep.required {S : Set (Vec ι)} (h : Rep c d z p q)
    (m : z ∈ ordinary (input c S)) : ∃ t, p+t ∈ S ∧ q+t ∈ S := by
  obtain ⟨x,⟨j,u,hx,hu⟩,y,⟨k,v,hy,hv⟩,e⟩ := m
  let l := d+j+k
  obtain ⟨t,rfl,rfl⟩ := (h.more (show d ≤ l by unfold l; omega)).force
    (widen hx (by unfold l; omega)) (widen hy (by unfold l; omega)) e
  exact ⟨t,hu,hv⟩

theorem rec_subset (A : Set ℕ) : D_A A ⊆ ordinary A := by
  intro s hs
  obtain ⟨x,y,hx,hy,_,_,e⟩ := (mem_iff A s).mp hs 0
  exact ⟨x,hx,y,hy,e⟩

def rich (c : ℕ → ι) := ∀ i m, ∃ k ≥ m, c k = i

-- A finite family of prescribed multiplicities can be built one unit at a time.
theorem vec_ind [Fintype ι] {P : Vec ι → Prop} (z0 : P 0)
    (inc : ∀ t i, P t → P (t+unitAt i)) (t : Vec ι) : P t := by
  classical
  suffices ∀ s : Finset ι, P (fun i => if i ∈ s then t i else 0) by
    simpa using this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simpa [Pi.zero_def] using z0
  | @insert i s hi ih =>
    let w : Vec ι := fun j => if j ∈ s then t j else 0
    have f (n : ℕ) : P (fun j => if j=i then n else w j) := by
      induction n with
      | zero =>
        have e : (fun j => if j=i then (0:ℕ) else w j) = w := by
          funext j
          by_cases h : j=i <;> simp [h,w,hi]
        rw [e]; exact ih
      | succ n hn =>
        have e : (fun j => if j=i then n+1 else w j) =
            (fun j => if j=i then n else w j) + unitAt i := by
          funext j
          by_cases h : j=i <;> simp [unitAt,h]
        rw [e]; exact inc _ _ hn
    convert f (t i) using 1
    funext j
    by_cases h : j=i <;> simp [h,w]

end
end Erdos332.Counts

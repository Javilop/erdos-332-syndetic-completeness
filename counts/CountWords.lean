import ProbeTernary

/-! Digit counts and forced occurrences of each sign in balanced ternary. -/
namespace Erdos332.Counts
open Set Erdos332.Patch Erdos332.Probe
open scoped Classical
noncomputable section
set_option autoImplicit false

variable {ι : Type}
abbrev Vec (ι : Type) := ι → ℕ

def unitAt (i : ι) : Vec ι := fun j => if j = i then 1 else 0
def level (ι : Type) (n : ℕ) : Vec ι := fun _ => n

variable {c : ℕ → ι} {d a b : ℕ} {u v p q : Vec ι} {z : ℤ}

def word (c : ℕ → ι) : ℕ → ℕ → Vec ι → Prop
  | 0, x, w => x = 0 ∧ w = 0
  | k+1, x, w => ∃ y s, word c k y s ∧
        ((x=y ∧ w=s) ∨ (x=3^k+y ∧ w=s+unitAt (c k)))

def input (c : ℕ → ι) (S : Set (Vec ι)) : Set ℕ :=
  {x | ∃ d v, word c d x v ∧ v ∈ S}

theorem inFan (h : word c d a u) : a ∈ fan 0 d := by
  induction d generalizing a u with
  | zero => simp [word] at h; simp [fan,h.1]
  | succ k ih =>
    obtain ⟨y,s,h,(⟨rfl,_⟩|⟨rfl,_⟩)⟩ := h
    · exact ⟨_,ih h,Or.inl rfl⟩
    · exact ⟨y,ih h,Or.inr ⟨Nat.zero_le _,rfl⟩⟩

theorem counted (c : ℕ → ι) (h : a ∈ fan 0 d) : ∃ w, word c d a w := by
  induction d generalizing a with
  | zero => simp [fan] at h; exact ⟨0,h,rfl⟩
  | succ k ih =>
    obtain ⟨y,hy,rfl|⟨_,rfl⟩⟩ := h
    · obtain ⟨s,t⟩ := ih hy
      exact ⟨s,_,s,t,Or.inl ⟨rfl,rfl⟩⟩
    · obtain ⟨s,t⟩ := ih hy
      exact ⟨s+unitAt (c k),y,s,t,Or.inr ⟨rfl,rfl⟩⟩

theorem widen {k : ℕ} (h : word c d a u) (le : d ≤ k) : word c k a u := by
  induction k, le using Nat.le_induction with
  | base => exact h
  | succ k _ ih => exact ⟨a,u,ih,Or.inl ⟨rfl,rfl⟩⟩

inductive Rep (c : ℕ → ι) : ℕ → ℤ → Vec ι → Vec ι → Prop
  | empty : Rep c 0 0 0 0
  | keep {d : ℕ} {z : ℤ} {p q : Vec ι} : Rep c d z p q → Rep c (d+1) z p q
  | plus {d : ℕ} {z : ℤ} {p q : Vec ι} : Rep c d z p q →
      Rep c (d+1) ((↑(3^d : ℕ) : ℤ)+z) (p+unitAt (c d)) q
  | minus {d : ℕ} {z : ℤ} {p q : Vec ι} : Rep c d z p q →
      Rep c (d+1) (z-(↑(3^d : ℕ) : ℤ)) p (q+unitAt (c d))

theorem Rep.realizePair (h : Rep c d z p q) :
    ∃ x y : ℕ, word c d x p ∧ word c d y q ∧ (x:ℤ)-y=z := by
  induction h with
  | empty => exact ⟨0,0,⟨rfl,rfl⟩,⟨rfl,rfl⟩,by simp⟩
  | keep _ ih =>
    obtain ⟨x,y,hx,hy,e⟩ := ih
    exact ⟨x,y,widen hx (Nat.le_succ _),widen hy (Nat.le_succ _),e⟩
  | @plus k _ p q _ ih =>
    obtain ⟨x,y,hx,hy,e⟩ := ih
    exact ⟨3^k+x,y,⟨x,p,hx,Or.inr ⟨rfl,rfl⟩⟩,widen hy (Nat.le_succ _),by omega⟩
  | @minus k _ p q _ ih =>
    obtain ⟨x,y,hx,hy,e⟩ := ih
    exact ⟨x,3^k+y,widen hx (Nat.le_succ _),⟨y,q,hy,Or.inr ⟨rfl,rfl⟩⟩,by omega⟩

theorem Rep.short (h : Rep c d z p q) :
    - (↑(3^d : ℕ) : ℤ) < 2*z ∧ 2*z < (↑(3^d : ℕ) : ℤ) := by
  obtain ⟨x,y,hx,hy,e⟩ := h.realizePair
  have := shortFan (inFan hx)
  have := shortFan (inFan hy)
  omega

theorem makeRep (c : ℕ → ι) (ha : a ∈ fan 0 d) (hb : b ∈ fan 0 d) :
    ∃ p q, Rep c d ((a:ℤ)-b) p q := by
  induction d generalizing a b with
  | zero =>
    simp [fan] at ha hb
    simp only [ha,hb,Int.natCast_zero,sub_self]
    exact ⟨0,0,.empty⟩
  | succ k ih =>
    obtain ⟨x,hx,he⟩ := ha
    obtain ⟨y,hy,hf⟩ := hb
    obtain ⟨p,q,h⟩ := ih hx hy
    rcases he with he | ⟨_,he⟩ <;> rcases hf with hf | ⟨_,hf⟩ <;> subst a <;> subst b
    · exact ⟨_,_,h.keep⟩
    · rw [show (x:ℤ)-↑(3^k+y : ℕ) = (x:ℤ)-y-↑(3^k : ℕ) by omega]
      exact ⟨_,_,h.minus⟩
    · rw [show (↑(3^k+x : ℕ):ℤ)-y = ↑(3^k : ℕ)+((x:ℤ)-y) by omega]
      exact ⟨_,_,h.plus⟩
    · rw [show (↑(3^k+x : ℕ):ℤ)-↑(3^k+y : ℕ) = (x:ℤ)-y by omega]
      exact ⟨_,_,h.keep⟩

theorem centered (c : ℕ → ι) (lo : -(↑(3^d : ℕ) : ℤ) < 2*z)
    (hi : 2*z < (↑(3^d : ℕ) : ℤ)) : ∃ p q, Rep c d z p q := by
  obtain ⟨x,hx,y,hy,e⟩ := Erdos332.Patch.realize (Nat.zero_le d) z (by simp)
    (by simpa using lo) (by simpa using hi)
  rw [← e]
  exact makeRep c hx hy

theorem Rep.more {k : ℕ} (h : Rep c d z p q) (le : d ≤ k) : Rep c k z p q := by
  induction k, le using Nat.le_induction with
  | base => exact h
  | succ k _ ih => exact ih.keep

end
end Erdos332.Counts

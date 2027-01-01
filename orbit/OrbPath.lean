import OrbColumns

namespace Erdos332.Orbit
open scoped Classical
set_option autoImplicit false


variable {V : Type} {E : V → V → Prop} {x y z : V}
variable {a b d n t : ℕ} {f g : ℕ → V}

def walk (E : V → V → Prop) (x y : V) (n : ℕ) (f : ℕ → V) :=
  f 0 = x ∧ f n = y ∧ ∀ i < n, E (f i) (f (i+1))

def link (E : V → V → Prop) (x y : V) (n : ℕ) := ∃ f, walk E x y n f

def connected (E : V → V → Prop) := ∀ x y, ∃ n, 0 < n ∧ link E x y n

def cycleAt (E : V → V → Prop) (o : V) (n : ℕ) (f : ℕ → V) := walk E o o n f

def splice (a : ℕ) (f g : ℕ → V) (i : ℕ) := if i < a then f i else g (i-a)

theorem left_of_splice (h : f a = g 0) (ht : t ≤ a) : splice a f g t = f t := by
  rcases ht.eq_or_lt with rfl|hlt
  · simp [splice,h]
  rw [splice,ite_eq_left hlt]

theorem right_of_splice (a t : ℕ) (f g : ℕ → V) : splice a f g (a+t) = g t := by
  rw [splice, ite_eq_right (by omega),Nat.add_sub_cancel_left]

theorem walk.join (ha : walk E x y a f) (hb : walk E y z b g) :
    walk E x z (a+b) (splice a f g) := by
  have hc := ha.2.1.trans hb.1.symm
  refine ⟨(left_of_splice hc (Nat.zero_le _)).trans ha.1,
    (right_of_splice ..).trans hb.2.1,fun i hi => ?_⟩
  by_cases h : i < a
  · rw [left_of_splice hc h.le,left_of_splice hc h]
    exact ha.2.2 i h
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt h)
  rw [add_assoc,right_of_splice,right_of_splice]
  exact hb.2.2 t (by omega)

theorem link.join (ha : link E x y a) (hb : link E y z b) : link E x z (a+b) := by
  obtain ⟨_,hu⟩ := ha
  obtain ⟨_,hv⟩ := hb
  exact ⟨_,hu.join hv⟩

theorem link.id (E : V → V → Prop) (x : V) : link E x x 0 :=
  ⟨fun _ => x,rfl,rfl,fun _ h => by omega⟩

theorem link.repeatN (h : link E x x n) (k : ℕ) : link E x x (n*k) := by
  induction k with
  | zero => rw [Nat.mul_zero];exact link.id E x
  | succ k ih => rw [Nat.mul_succ];exact ih.join h

theorem link.on_word (he : ∀ i, E (f i) (f (i+1))) (a b : ℕ) :
    link E (f a) (f (a+b)) b :=
  ⟨fun i => f (a+i),rfl,rfl,fun i _ => by dsimp only; rw [← add_assoc];exact he _⟩

theorem walk.cut (h : walk E x y n f) (ht : t ≤ n) : link E x (f t) t ∧
    link E (f t) y (n-t) := by
  exact ⟨⟨f,h.1,rfl,fun i hi => h.2.2 i (hi.trans_le ht)⟩,
    ⟨fun i => f (t+i),by simp,by simp [Nat.add_sub_of_le ht,h.2.1],
      fun i hi => by dsimp only; rw [← add_assoc];exact h.2.2 _ (by omega)⟩⟩

theorem visit_two (ha : link E x y a) (hd : link E y z d) (hb : link E z x b) :
    ∃ f, cycleAt E x (a+d+b) f ∧ f a = y ∧ f (a+d) = z := by
  obtain ⟨f,hf⟩ := ha
  obtain ⟨g,hg⟩ := hd
  obtain ⟨l,hl⟩ := hb
  have hp := hf.join hg
  refine ⟨_,hp.join hl,?_,?_⟩
  · rw [left_of_splice (hp.2.1.trans hl.1.symm) (Nat.le_add_right a d),left_of_splice (hf.2.1.trans hg.1.symm) le_rfl,hf.2.1]
  · rw [left_of_splice (hp.2.1.trans hl.1.symm) le_rfl,hp.2.1]

end Erdos332.Orbit

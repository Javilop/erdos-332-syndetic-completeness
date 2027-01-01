import OrbScan
namespace Erdos332.Orbit
open scoped Classical
set_option autoImplicit false

/-- Two counters point to future marks. Value h+1 is a blank. -/
abbrev Counters (h : ℕ) := Fin (h+2) × Fin (h+2)

def pattern {h : ℕ} (x : Counters h) : Word h :=
  fun i => decide (i.val = x.1.val ∨ i.val = x.2.val)

def clip (h a t : ℕ) : Fin (h+2) :=
  ⟨if t ≤ a then min (h+1) (a-t) else h+1,by split <;> omega⟩

def frame (h a b t : ℕ) : Counters h := (clip h a t,clip h b t)

def glide {h : ℕ} (x y : Counters h) := edge (pattern x) (pattern y)

theorem frame_on (h a b t : ℕ) (i : Fin (h+1)) :
    pattern (frame h a b t) i = true ↔ t+i.val=a ∨ t+i.val=b := by
  unfold pattern
  rw [decide_eq_true_iff]
  simp only [frame,clip]
  split <;> split <;> omega

theorem glides (h a b t : ℕ) : glide (frame h a b t) (frame h a b (t+1)) := by
  intro i hi
  apply Bool.eq_iff_iff.mpr
  rw [frame_on,frame_on]
  simp only
  omega

def blank (h : ℕ) : Counters h := (⟨h+1,by omega⟩,⟨h+1,by omega⟩)
def delay {h : ℕ} (a : Fin (h+2)) := if a.val ≤ h then a.val else 2*(h+1)

theorem erase_frame {h : ℕ} (x : Counters h) :
    link glide x (blank h) (h+1) := by
  refine ⟨frame h (delay x.1) (delay x.2),?_,?_,fun i _ => glides _ _ _ i⟩
  all_goals
    apply Prod.ext <;> apply Fin.ext <;> simp only [frame,clip,delay,blank] <;>
      split_ifs <;> omega

theorem add_frame {h : ℕ} (x : Counters h) :
    link glide (blank h) x (h+1) := by
  refine ⟨frame h (h+1+x.1.val) (h+1+x.2.val),?_,?_,fun i _ => glides _ _ _ i⟩
  all_goals
    apply Prod.ext <;> apply Fin.ext <;> simp only [frame,clip,blank] <;>
      split_ifs <;> omega

theorem glide_connected (h : ℕ) : connected (@glide h) :=
  fun x y => ⟨_,by show 0 < (h+1)+(h+1); omega,(erase_frame x).join (add_frame y)⟩

theorem glide_demand (h : ℕ) : demand (@glide h) (fun x => pattern x 0) 1 := by
  intro t
  refine ⟨t,le_rfl,by omega,frame h 0 t 0,frame h 0 t t,
    (frame_on ..).mpr (Or.inl rfl),(frame_on ..).mpr (Or.inr rfl),?_⟩
  exact ⟨frame h 0 t,rfl,rfl,fun i _ => glides _ _ _ i⟩

/-- All factors with zero, one or two marks suffice at this scale. -/
theorem two_marks {h : ℕ} {a : Tape}
    (hd : ∀ x : Counters h, ∃ n, pattern x = readAt a h n) : test a h 1 :=
  graph_test pattern (glide_connected h) hd (fun _ _ hxy => hxy) (glide_demand h)

end Erdos332.Orbit

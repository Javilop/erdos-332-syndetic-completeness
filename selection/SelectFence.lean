import SelectWidth

/-! A moving finite prefix. Beyond it we can keep a progression with
arbitrarily large step while staying inside the domain of good inputs. -/
namespace Erdos332.Quota.Select
set_option autoImplicit false

abbrev Good (A : Set ℕ) := HasBoundedGaps (D_A A)
abbrev Menu := ℕ → Set ℕ → ℕ → ℕ
def agrees (A B : Set ℕ) (u : ℕ) := ∀ n < u, n ∈ A ↔ n ∈ B

/-- Continuity of each discrete output coordinate relative to the good inputs. -/
def localOnGood (E : Menu) : Prop :=
  ∀ i A j, Good A → ∃ u, ∀ B, Good B → agrees A B u → E i B j = E i A j

def spaced (B : Set ℕ) (u p : ℕ) : Prop :=
  ∀ x ∈ B, ∀ y ∈ B, u ≤ x → x < y → x+p ≤ y

def tailAP (u p : ℕ) : Set ℕ := {x | ∃ k : ℕ, x = u + k*p}

theorem ap_good {A : Set ℕ} (u p : ℕ) (hp : 0 < p) (h : tailAP u p ⊆ A) :
    Good A := by
  refine ⟨p,hp,(unsigned hp).mpr ?_⟩
  intro z hz
  let k := (z-1)/p
  have he : z-1 = k*p + (z-1)%p := by
    unfold k
    rw [Nat.mul_comm, Nat.add_comm]
    exact (Nat.mod_add_div (z-1) p).symm
  have hl := Nat.mod_lt (z-1) hp
  refine ⟨(k+1)*p,?_,by rw [Nat.add_mul,one_mul];omega,?_⟩
  · apply (mem_iff _ _).mpr
    intro N
    have hu : N ≤ N*p := Nat.le_mul_of_pos_right _ hp
    have hv : (N+(k+1))*p = N*p+(k+1)*p := Nat.add_mul _ _ _
    exact ⟨u+(N+(k+1))*p,u+N*p,h ⟨_,rfl⟩,h ⟨_,rfl⟩,by omega,by omega,by omega⟩
  rw [Nat.add_mul,one_mul]
  omega

theorem ap_spaced (u p : ℕ) : spaced (tailAP u p) 0 p := by
  rintro _ ⟨k,rfl⟩ _ ⟨l,rfl⟩ _ h
  have hkl : k+1 ≤ l := by
    by_contra hn
    have hl := Nat.mul_le_mul_right p (show l ≤ k by omega)
    omega
  have he := Nat.mul_le_mul_right p hkl
  rw [Nat.add_mul,one_mul] at he
  omega

structure Frame where
  lock : ℕ
  core : Set ℕ
  extra : Set ℕ
  valid : Good (core ∪ extra)

def Frame.input (w : Frame) : Set ℕ := w.core ∪ w.extra

def origin : Frame := ⟨0,tailAP 0 1,∅,ap_good 0 1 (by decide) (fun _ hx => Or.inl hx)⟩

variable {E : Menu}

theorem freeze (h : localOnGood E) (w : Frame) (j s : ℕ) :
    ∃ u, ∀ B, Good B → agrees w.input B u → ∀ i ≤ s, E i B j = E i w.input j := by
  induction s with
  | zero =>
    obtain ⟨u,hu⟩ := h 0 w.input j w.valid
    exact ⟨u,fun B hb he i hi => by rw [show i = 0 by omega];exact hu B hb he⟩
  | succ s ih =>
    obtain ⟨u,hu⟩ := ih
    obtain ⟨v,hv⟩ := h (s+1) w.input j w.valid
    refine ⟨u+v,fun B hb he i hi => ?_⟩
    by_cases hn : i ≤ s
    · exact hu B hb (fun x hx => he x (by omega)) i hn
    rw [show i = s+1 by omega]
    exact hv B hb (fun x hx => he x (by omega))

def span (s : ℕ) := (s+1)^3

noncomputable def cut (h : localOnGood E) (w : Frame) (s : ℕ) : ℕ :=
  w.lock + (freeze h w (span s) s).choose + (s+1) +
    ∑ i ∈ Finset.range (s+1), E i w.input (span s)

theorem cut_large (h : localOnGood E) (w : Frame) (s : ℕ) :
    w.lock + s < cut h w s := by unfold cut;omega

theorem cut_frozen (h : localOnGood E) (w : Frame) (s : ℕ) (A : Set ℕ)
    (ha : Good A) (he : agrees w.input A (cut h w s)) {i : ℕ} (hi : i ≤ s) :
    w.lock + s + E i A (span s) < cut h w s := by
  have hh := (freeze h w (span s) s).choose_spec A ha
    (fun x hx => he x (by unfold cut; omega)) i hi
  have hl : E i w.input (span s) ≤ ∑ j ∈ Finset.range (s+1), E j w.input (span s) :=
    by
      have hx := Finset.sum_erase_add (Finset.range (s+1))
        (fun j => E j w.input (span s)) (Finset.mem_range.mpr (show i < s+1 by omega))
      rw [← hx]
      exact Nat.le_add_left _ _
  rw [hh]
  unfold cut
  omega

end Erdos332.Quota.Select

import SelectFence

/-! Arrange good extensions agreeing on increasingly long prefixes, each
with one new marked point. Deleting all marks leaves gaps tending to infinity. -/
namespace Erdos332.Quota.Select
set_option autoImplicit false

variable {E : Menu} (h : localOnGood E)

noncomputable def addLeft (w : Frame) (s : ℕ) := cut h w s + (s+1)
noncomputable def mark (w : Frame) (s : ℕ) := addLeft h w s + label s
noncomputable def horizon (w : Frame) (s : ℕ) := mark h w s + 1 + (s+2)

noncomputable def extendCore (w : Frame) (s : ℕ) : Set ℕ :=
  {x | (x < cut h w s ∧ x ∈ w.core) ∨ x = addLeft h w s ∨ x ∈ tailAP (horizon h w s) (s+2)}

noncomputable def advance (w : Frame) (s : ℕ) : Frame :=
  ⟨mark h w s + 1,extendCore h w s,insert (mark h w s) w.extra,
    ap_good (horizon h w s) (s+2) (by omega)
      (fun _ hx => Or.inl (Or.inr (Or.inr hx)))⟩

theorem ladder (w : Frame) (s : ℕ) :
    w.lock + s < cut h w s ∧ cut h w s + (s+1) = addLeft h w s ∧
    addLeft h w s < mark h w s ∧ mark h w s + 1 = (advance h w s).lock ∧
    (advance h w s).lock + (s+2) = horizon h w s :=
  ⟨cut_large h w s,rfl,Nat.lt_add_of_pos_right (label_pos _),rfl,rfl⟩

theorem where_core (w : Frame) (s : ℕ) {x : ℕ} (hx : x ∈ (advance h w s).core) :
    (x < cut h w s ∧ x ∈ w.core) ∨ x = addLeft h w s ∨
    (horizon h w s ≤ x ∧ x ∈ tailAP (horizon h w s) (s+2)) := by
  rcases hx with a|a|a
  · exact Or.inl a
  · exact Or.inr (Or.inl a)
  refine Or.inr (Or.inr ⟨?_,a⟩)
  obtain ⟨k,rfl⟩ := a
  exact Nat.le_add_right _ _

theorem agrees_step (w : Frame) (s : ℕ) :
    agrees w.core (advance h w s).core (cut h w s) := by
  intro x hx
  refine ⟨fun h1 => Or.inl ⟨hx,h1⟩,fun h1 => ?_⟩
  obtain ⟨_,u,v,t,z⟩ := ladder h w s
  rcases where_core h w s h1 with a|a|a
  · exact a.2
  · omega
  omega

theorem spaced_step (w : Frame) (s : ℕ) {u p : ℕ}
    (hp : p ≤ s+1) (hs : spaced w.core u p) :
    spaced (advance h w s).core u p := by
  intro x hx y hy hu hxy
  obtain ⟨_,i,j,k,l⟩ := ladder h w s
  rcases where_core h w s hx with a|a|a <;> rcases where_core h w s hy with b|b|b
  · exact hs x a.2 y b.2 hu hxy
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  exact (Nat.add_le_add_left (show p ≤ s+2 by omega) x).trans
    (ap_spaced _ _ x a.2 y b.2 (Nat.zero_le _) hxy)

theorem spaced_new (w : Frame) (s : ℕ) :
    spaced (advance h w s).core (advance h w s).lock (s+2) := by
  intro x hx y hy hu hxy
  obtain ⟨_,i,j,k,l⟩ := ladder h w s
  have hh : ∀ a ∈ (advance h w s).core, (advance h w s).lock ≤ a →
      a ∈ tailAP (horizon h w s) (s+2) := by
    intro a ha hu'
    rcases where_core h w s ha with b|b|b
    · omega
    · omega
    exact b.2
  exact ap_spaced _ _ _ (hh x hx hu) _ (hh y hy (hu.trans hxy.le)) (Nat.zero_le _) hxy

noncomputable def frame : ℕ → Frame
  | 0 => origin
  | s+1 => advance h (frame s) s

noncomputable def leftAt (s : ℕ) := addLeft h (frame h s) s
noncomputable def red (s : ℕ) := mark h (frame h s) s

theorem locks : StrictMono (fun s => (frame h s).lock) := by
  apply strictMono_nat_of_lt_succ
  intro s
  change (frame h s).lock < (advance h (frame h s) s).lock
  obtain ⟨a,b,c,d,_⟩ := ladder h (frame h s) s
  omega

theorem marks_before (s : ℕ) (x : ℕ) :
    x ∈ (frame h s).extra ↔ ∃ j < s, x = red h j := by
  induction s with
  | zero => simp [frame,origin]
  | succ s ih =>
    change x ∈ insert (red h s) (frame h s).extra ↔ _
    rw [Set.mem_insert_iff,ih]
    constructor
    · rintro (he|⟨j,hj,hx⟩)
      · exact ⟨s,by omega,he⟩
      exact ⟨j,by omega,hx⟩
    rintro ⟨j,hj,hx⟩
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ hj) with h1|h1
    · exact Or.inr ⟨j,h1,hx⟩
    exact Or.inl (h1 ▸ hx)

theorem prefix_agreement {s t : ℕ} (hs : s ≤ t) :
    agrees (frame h s).core (frame h t).core (frame h s).lock := by
  induction t, hs using Nat.le_induction with
  | base => exact fun _ _ => Iff.rfl
  | succ t ht ih =>
    intro i hi
    have hu : (frame h s).lock ≤ (frame h t).lock := (locks h).monotone ht
    have hv := cut_large h (frame h t) t
    exact (ih i hi).trans (agrees_step h (frame h t) t i (by omega))

theorem spacing {s t : ℕ} (hs : s ≤ t) :
    spaced (frame h t).core (frame h s).lock (s+1) := by
  induction t, hs using Nat.le_induction with
  | base =>
    cases s with
    | zero => exact ap_spaced _ _
    | succ s => exact spaced_new h (frame h s) s
  | succ t ht ih => exact spaced_step h (frame h t) t (by omega) ih

end Erdos332.Quota.Select

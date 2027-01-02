import OvCost

/-! Finite profiles with freely repeated distances, without a spacing hypothesis on A. -/
namespace Erdos332.Overlap
open Finset
noncomputable section
set_option autoImplicit false

theorem add_pair {F : Finset ℕ} {a b d H : ℕ} (h : ∀ t ∈ F, t+H < b)
    (hab : b < a) (hd : 0 < d) (hd' : d < H) :
    hits (insert a (insert b F)) d = hits F d + (if a=b+d then 1 else 0) := by
  let G := F.filter fun t => t+d ∈ F
  have hb : b ∉ G := by
    intro hy
    have := h b (mem_filter.mp hy).1
    omega
  have eq : ((insert a (insert b F)).filter fun t => t+d ∈ insert a (insert b F)) =
      if a=b+d then insert b G else G := by
    ext x
    by_cases e : x = a
    · subst x
      have ha' : a+d ∉ F := fun w => by have := h _ w; omega
      have h₀ : a ∉ F := fun w => by have := h _ w; omega
      split <;> simp [G, ha',h₀,hd.ne',show a+d ≠ b by omega,hab.ne']
    by_cases e' : x = b
    · subst x
      have h₁ : b+d ∉ F := fun w => by have := h _ w; omega
      split <;> rename_i hh
      · simp [hh]
      · simp [G, h₁, Ne.symm hh,hd.ne']
    by_cases e'' : x ∈ F
    · have h₀ := h x e''
      split <;> simp [G, e, e', e'',show x+d ≠ b by omega,show x+d ≠ a by omega]
    · split <;> simp [G,e,e',e'']
  unfold hits
  rw [eq]
  split
  · exact card_insert_of_notMem hb
  · exact (Nat.add_zero _).symm

def profile (H : ℕ) (f : ℕ → ℕ) (F : Finset ℕ) : Prop :=
  ∀ d, 0 < d → d < H → hits F d = f d

theorem append_gap {A : Set ℕ} {F : Finset ℕ} {H g : ℕ}
    (hs : sample A H F) (hg : 0 < g) (hr : (g:ℤ) ∈ D_A A) :
    ∃ G, sample A H G ∧ G.card ≤ F.card + 2 ∧ ∀ d, 0 < d → d < H →
      hits G d = hits F d + (if d=g then 1 else 0) := by
  obtain ⟨M,hM⟩ := F.finite_toSet.bddAbove
  obtain ⟨a,b,ha,hb,hl,hr',hd⟩ := (mem_iff A g).mp hr (M+H+1)
  refine ⟨insert a (insert b F), ?_, ?_, ?_⟩
  · intro x hx
    simp only [mem_insert] at hx
    rcases hx with rfl|rfl|hx
    · exact ⟨ha,by omega⟩
    · exact ⟨hb,by omega⟩
    · exact hs _ hx
  · have h₁ := Finset.card_insert_le a (insert b F)
    have h₂ := Finset.card_insert_le b F
    omega
  · intro d hp h'
    have h : ∀ t ∈ F, t+H < b := fun t ht => by
      have h₀ : t ≤ M := hM ht
      omega
    rw [add_pair h (by omega : b < a) hp h']
    congr 1
    split <;> split <;> omega

theorem bounded_profile {A : Set ℕ} {H : ℕ} (f : ℕ → ℕ) (B : ℕ)
    (cap : ∀ i < H, f i ≤ B)
    (hr : ∀ d, 0 < d → d < H → 0 < f d → (d:ℤ) ∈ D_A A) :
    ∃ F, sample A H F ∧ F.card ≤ H*(2*B) ∧ profile H f F := by
  have step : ∀ n : ℕ, n ≤ H → ∃ F, sample A H F ∧ F.card ≤ n*(2*B) ∧
      ∀ d, 0 < d → d < H → hits F d = if d < n then f d else 0 := by
    intro n hn
    induction n with
    | zero =>
      exact ⟨∅,by simp [sample],by simp,fun d _ _ => by simp [hits]⟩
    | succ n ih =>
      obtain ⟨F,hs,sz,hf⟩ := ih (by omega)
      have sn : F.card ≤ (n+1)*(2*B) := by rw [Nat.succ_mul];omega
      by_cases n₀ : n = 0
      · refine ⟨F,hs,sn,fun d hd he => ?_⟩
        rw [hf d hd he]
        split <;> split <;> omega
      by_cases hn' : 0 < f n
      · have recu := hr n (by omega) hn hn'
        suffices aux : ∀ p : ℕ, ∃ G, sample A H G ∧ G.card ≤ F.card + 2*p ∧
            ∀ d, 0 < d → d < H → hits G d = (if d < n then f d else 0) + (if d=n then p else 0) by
          obtain ⟨G,hs',sg,hb⟩ := aux (f n)
          refine ⟨G,hs',by rw [Nat.succ_mul]; have := cap n hn; omega,fun d hd he => ?_⟩
          rw [hb d hd he]
          by_cases h : d = n
          · simp [h]
          · split_ifs <;> omega
        intro p
        induction p with
        | zero =>
          refine ⟨F,hs,by simp,fun d hd he => ?_⟩
          simp [hf d hd he]
        | succ p ih' =>
          obtain ⟨G,hs',sg,hh⟩ := ih'
          obtain ⟨R,hb,sr,hw⟩ := append_gap hs' (by omega) recu
          refine ⟨R,hb,by omega,fun d hd he => ?_⟩
          rw [hw d hd he, hh d hd he]
          split_ifs <;> omega
      · refine ⟨F,hs,sn,fun d hd he => ?_⟩
        rw [hf d hd he]
        by_cases h : d=n
        · simp [h,Nat.eq_zero_of_not_pos hn']
        · split_ifs <;> omega
  obtain ⟨F,hs,sz,hf⟩ := step H le_rfl
  exact ⟨F,hs,sz,fun d hd he => by simpa [he] using hf d hd he⟩

theorem realize {A : Set ℕ} {H : ℕ} (f : ℕ → ℕ)
    (hr : ∀ d, 0 < d → d < H → 0 < f d → (d:ℤ) ∈ D_A A) :
    ∃ F, sample A H F ∧ profile H f F := by
  obtain ⟨B,hB⟩ := ((range H).image f).finite_toSet.bddAbove
  obtain ⟨F,hs,_,hp⟩ := bounded_profile f B
    (fun i hi => hB (Finset.mem_image_of_mem f (mem_range.mpr hi))) hr
  exact ⟨F,hs,hp⟩

end
end Erdos332.Overlap

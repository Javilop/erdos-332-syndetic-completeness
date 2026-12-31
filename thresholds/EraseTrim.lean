import EraseTower

/-! The geometric loss budget works simultaneously for every finite horizon. -/
namespace Erdos332.Quota.Erase
open Finset
open scoped Classical
set_option autoImplicit false

variable {T : Set ℕ} {C n : ℕ} {B : ℕ → Band} {X : Finset ℕ}

theorem charge (hb : tower T C B) (hx : controlled T (height B n) (stage B n) X) :
    ∃ Y ⊆ X, controlled T (height B (n+1)) (stage B (n+1)) Y ∧
      C * 2^(n+1) * (X.card - Y.card) ≤ X.card := by
  obtain ⟨hw,hp,hbr⟩ := hb n
  obtain ⟨t,_,ht⟩ := cheap_cut (B n) X
  refine ⟨X.filter (fun x => ¬(B n).cut t x),filter_subset _ _,?_,?_⟩
  · rw [height]
    apply extend _ t hbr _ _ _ hx
    · have := (B n).wh; omega
    · intro d hd
      have := stage_bound hb n d hd
      omega
    rintro d ⟨i,hi,hd⟩
    by_cases h : i = n
    · subst i; exact Or.inr (limits hb hd).2.1
    exact Or.inl ⟨i,by omega,hd⟩
  have hc := @card_filter_add_card_filter_not ℕ X ((B n).cut t) _ _
  rw [← hp,show X.card - (X.filter (fun x => ¬(B n).cut t x)).card =
    (X.filter ((B n).cut t)).card from by omega]
  exact ht

theorem telescope {x y z : ℕ} (hy : y ≤ x) (hz : z ≤ y)
    (h1 : C*2^n*(x-y) + x ≤ 2^n*x) (h2 : C*2^(n+1)*(y-z) ≤ y) :
    C*2^(n+1)*(x-z) + x ≤ 2^(n+1)*x := by
  rw [show x-z = x-y + (y-z) by omega,Nat.mul_add,pow_succ]
  rw [pow_succ] at h2
  nlinarith only [h1,h2,hy]

theorem trim (hb : tower T C B) (X : Finset ℕ) (n : ℕ) :
    ∃ Y ⊆ X, controlled T (height B n) (stage B n) Y ∧
      C*2^n*(X.card-Y.card) + X.card ≤ 2^n * X.card := by
  induction n with
  | zero =>
    have h : stage B 0 = ∅ := by ext; simp [stage]
    rw [h]
    exact ⟨X,Subset.refl _,empty_control _ _ _,by simp⟩
  | succ n ih =>
    obtain ⟨Y,hy,hc,hl⟩ := ih
    obtain ⟨Z,hz,he,hp⟩ := charge hb hc
    exact ⟨Z,Subset.trans hz hy,he,telescope (card_le_card hy) (card_le_card hz) hl hp⟩

theorem keep (hb : tower T C B) {k : ℕ} (hk : 0 < k)
    (hc : cap T (height B n) X k) :
    ∃ Z ⊆ X, independent (stage B n) Z ∧ C * X.card ≤ C * k * Z.card + X.card := by
  obtain ⟨Y,hy,hyc,hl⟩ := trim hb X n
  obtain ⟨Z,hz,he,hkz⟩ := heavy_class hk
    (hyc Y (Subset.refl _) k (fun _ hs => hc _ (Subset.trans hs hy)))
  have h : C*(X.card-Y.card) ≤ X.card := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 2^n from Nat.pow_pos (by decide))
    rw [← Nat.mul_assoc,Nat.mul_comm (2^n) C]
    exact le_trans (Nat.le_add_right _ _) hl
  have hd := Nat.mul_le_mul_left C hkz
  have heq : C * X.card = C*(X.card-Y.card) + C*Y.card := by
    rw [← Nat.mul_add,Nat.sub_add_cancel (card_le_card hy)]
  refine ⟨Z,Subset.trans hz hy,he,?_⟩
  rw [Nat.mul_assoc]
  omega

end Erdos332.Quota.Erase

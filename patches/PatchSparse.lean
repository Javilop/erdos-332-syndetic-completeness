import PatchAligned

namespace Erdos332.Patch
open Set
open scoped Classical
noncomputable section
set_option autoImplicit false

def ternary : Set ℕ := {a | ∃ d, a ∈ fan 0 d}

theorem extendFan {x p n k : ℕ} (h : x ∈ fan p n) (hn : n ≤ k) : x ∈ fan 0 k := by
  induction k, hn using Nat.le_induction with
  | base =>
    induction n generalizing x with
    | zero => exact h
    | succ n ih =>
      obtain ⟨b,hb,hb'⟩ := h
      exact ⟨b,ih hb,hb'.imp_right fun hh => ⟨Nat.zero_le _,hh.2⟩⟩
  | succ k _ ih => exact ⟨x,ih,Or.inl rfl⟩

theorem subset_ternary (f : ℕ → Prop) (p : ℕ → ℕ) : stack f p ⊆ ternary := by
  rintro a ⟨d,_,b,hb,rfl⟩
  exact ⟨d+1,b,extendFan hb le_rfl,Or.inr ⟨Nat.zero_le _,rfl⟩⟩

theorem mid {d x y z : ℕ} (hx : x ∈ fan 0 d) (hy : y ∈ fan 0 d)
    (hz : z ∈ fan 0 d) (he : x+z=2*y) : x = y := by
  induction d generalizing x y z with
  | zero => simp [fan] at hx hy; omega
  | succ d ih =>
    obtain ⟨a,ha,ha'⟩ := hx
    obtain ⟨b,hb,hb'⟩ := hy
    obtain ⟨c,hc,hc'⟩ := hz
    have := shortFan ha
    have := shortFan hb
    have := shortFan hc
    have hab := ih ha hb hc (by omega)
    omega

theorem no_three {A : Set ℕ} (ha : A ⊆ ternary) :
    ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, x+z=2*y → x=y := by
  intro x hx y hy z hz h
  obtain ⟨i,hi⟩ := ha hx
  obtain ⟨j,hj⟩ := ha hy
  obtain ⟨k,hk⟩ := ha hz
  exact mid (d := i+j+k) (extendFan hi (by omega)) (extendFan hj (by omega))
    (extendFan hk (by omega)) h

theorem fan_count (k : ℕ) : (fan 0 k).Finite ∧ (fan 0 k).ncard ≤ 2^k := by
  induction k with
  | zero => simp [fan]
  | succ k ih =>
    let S := fan 0 k
    let T := (fun n => 3^k+n) '' S
    have sub : fan 0 (k+1) ⊆ S ∪ T := by
      rintro x ⟨y,hy,rfl|⟨_,rfl⟩⟩
      · exact Or.inl hy
      · exact Or.inr ⟨_,hy,rfl⟩
    have hst : (S ∪ T).Finite := ih.1.union (ih.1.image _)
    have hcnt := (ncard_le_ncard sub hst).trans (ncard_union_le S T)
    have ht : T.ncard ≤ S.ncard := ncard_image_le ih.1
    have hs : S.ncard ≤ 2^k := ih.2
    exact ⟨hst.subset sub,by rw [pow_succ]; omega⟩

theorem residue {x : ℕ} (h : x ∈ ternary) (k : ℕ) : x % 3^k ∈ fan 0 k := by
  obtain ⟨d,hd⟩ := h
  have he := extendFan hd (Nat.le_add_right d k)
  obtain ⟨z,hz,l,hl,rfl⟩ := (splitFan (Nat.le_add_left k d) _).mp he
  have dv : 3^k ∣ z := by simpa using divFan hz
  obtain ⟨b,rfl⟩ := dv
  have hlt : l < 3^k := by have := shortFan hl; omega
  rwa [Nat.mul_add_mod,Nat.mod_eq_of_lt hlt]

theorem interval_count {A : Set ℕ} (ha : A ⊆ ternary) (k N z : ℕ) :
    (A ∩ Ico z (z+N)).ncard ≤ (N / 3^k + 1)*2^k := by
  let Q : ℕ := 3^k
  have hp : 0 < Q := Nat.pow_pos (by decide)
  let f (a : ℕ) := ((a-z)/Q,a%Q)
  have hf : ∀ a ∈ A ∩ Ico z (z+N), f a ∈ Iio (N/Q+1) ×ˢ fan 0 k := by
    rintro a ⟨h,_,hh⟩
    exact ⟨Nat.lt_succ_of_le (Nat.div_le_div_right (show a-z ≤ N by omega)),residue (ha h) _⟩
  have hinj : InjOn f (A ∩ Ico z (z+N)) := by
    intro a ha b hb he
    have ea := (mem_Ico.mp ha.2).1
    have eb := (mem_Ico.mp hb.2).1
    have eq1 : (a-z)/Q = (b-z)/Q := congrArg Prod.fst he
    have eq2 : a%Q = b%Q := congrArg Prod.snd he
    have h1 := Nat.div_add_mod (a-z) Q
    have h2 := Nat.div_add_mod (b-z) Q
    rw [eq1] at h1
    have h3 := Nat.mod_lt (a-z) hp
    have h4 := Nat.mod_lt (b-z) hp
    have h5 := Nat.div_add_mod a Q
    have h6 := Nat.div_add_mod b Q
    rw [eq2] at h5
    rcases lt_trichotomy (a/Q) (b/Q) with h|h|h
    · have h7 := Nat.mul_le_mul_left Q h
      rw [Nat.mul_succ] at h7
      omega
    · rw [h] at h5
      omega
    · have h7 := Nat.mul_le_mul_left Q h
      rw [Nat.mul_succ] at h7
      omega
  have h := ncard_le_ncard_of_injOn f hf hinj ((finite_Iio _).prod (fan_count k).1)
  rw [ncard_prod,← Finset.coe_Iio,ncard_coe_finset,Nat.card_Iio] at h
  exact h.trans (Nat.mul_le_mul_left _ (fan_count k).2)

theorem sparse {A : Set ℕ} (ha : A ⊆ ternary) : BanachZero A := by
  intro K
  let k := 2*(2*K)
  have gap : 2*K*2^k ≤ (3:ℕ)^k := by
    unfold k
    rw [Nat.pow_mul 2 2 (2*K),Nat.pow_mul 3 2 (2*K)]
    have hn : 2*K ≤ 2^(2*K) := (Nat.lt_pow_self (by decide)).le
    apply (Nat.mul_le_mul_right _ hn).trans
    rw [← mul_pow]
    exact Nat.pow_le_pow_left (by decide) _
  let Q : ℕ := 3^k
  refine ⟨Q,fun N hN z => ?_⟩
  have hlo : 1 ≤ N / Q := Nat.div_pos hN (Nat.pow_pos (by decide))
  have hhi : 2*K*2^k * (N/Q) ≤ N := (Nat.mul_le_mul_right _ gap).trans (Nat.mul_div_le _ _)
  apply (Nat.mul_le_mul_left K (interval_count ha k N z)).trans
  change K * ((N / Q + 1) * 2^k) ≤ N
  rw [Nat.mul_comm (N / Q + 1),← Nat.mul_assoc]
  apply le_trans (Nat.mul_le_mul_left (K*2^k) (show N/Q+1 ≤ 2*(N/Q) by omega))
  rwa [← Nat.mul_assoc,Nat.mul_comm (K*2^k),← Nat.mul_assoc]

end
end Erdos332.Patch

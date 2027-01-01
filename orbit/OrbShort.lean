import OrbPath

namespace Erdos332.Orbit
open scoped Classical
set_option autoImplicit false

variable {V : Type} [Fintype V] {E : V → V → Prop} {x y o : V}
variable {p n m j : ℕ}

theorem collision (f : ℕ → V) (hp : 0 < p) (h : Fintype.card V * p ≤ n) :
    ∃ a b : ℕ, a < b ∧ b ≤ n ∧ f a = f b ∧ a ≡ b [MOD p] := by
  let g (i : Fin (n+1)) : V × Fin p := (f i,⟨i.val%p,Nat.mod_lt _ hp⟩)
  obtain ⟨a,b,hn,he⟩ := Fintype.exists_ne_map_eq_of_card_lt g
    (by rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin];omega)
  have he1 : f a = f b := congrArg Prod.fst he
  have he2 : a.val ≡ b.val [MOD p] := congrArg (fun t : V × Fin p => t.2.val) he
  rcases lt_or_gt_of_ne hn with hl|hl
  · exact ⟨a,b,hl,by omega,he1,he2⟩
  exact ⟨b,a,hl,by omega,he1.symm,he2.symm⟩

theorem short (hp : 0 < p) (h : link E x y n) :
    ∃ i < Fintype.card V * p, link E x y i ∧ i ≡ n [MOD p] := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn : n < Fintype.card V * p
    · exact ⟨n,hn,h,Nat.ModEq.refl n⟩
    obtain ⟨f,hf⟩ := h
    obtain ⟨a,b,hab,hb,he,he'⟩ := collision f hp (le_of_not_gt hn)
    have h1 := (hf.cut (hab.le.trans hb)).1
    rw [he] at h1
    have hc := h1.join (hf.cut hb).2
    obtain ⟨t,ht,hu,hv⟩ := ih _ (by omega) hc
    have hd := he'.add_right (n-b)
    rw [Nat.add_sub_of_le hb] at hd
    exact ⟨t,ht,hu,hv.trans hd⟩

theorem little_loop (hc : connected E) (o : V) :
    ∃ p, 0 < p ∧ p ≤ Fintype.card V ∧ link E o o p := by
  obtain ⟨n,hn,f,hf⟩ := hc o o
  obtain ⟨a,b⟩ := hf.cut (show 1 ≤ n by omega)
  obtain ⟨d,hd,h,_⟩ := short (by decide : 0 < 1) b
  rw [mul_one] at hd
  exact ⟨1+d,by omega,by omega,a.join h⟩

theorem pad_equal (he : n ≡ m [MOD p]) (hle : n ≤ m) :
    ∃ t, m = p*t+n := by
  have h := Nat.div_le_div_right hle (c:=p)
  obtain ⟨t,ht⟩ := Nat.exists_eq_add_of_le h
  have hm := Nat.div_add_mod m p
  have hn := Nat.div_add_mod n p
  change n%p=m%p at he
  rw [ht,Nat.mul_add] at hm
  exact ⟨t,by omega⟩

theorem reach_left (loop : link E o o p) (hp : 0 < p) (h : link E o x n)
    (hj : Fintype.card V*p ≤ j) (he : n ≡ j [MOD p]) : link E o x j := by
  obtain ⟨t,ht,ha,hr⟩ := short hp h
  obtain ⟨k,eq⟩ := pad_equal (hr.trans he) (ht.le.trans hj)
  rw [eq]
  exact (loop.repeatN k).join ha

theorem reach_right (loop : link E o o p) (hp : 0 < p) (h : link E x o n)
    (hj : Fintype.card V*p ≤ j) (he : n ≡ j [MOD p]) : link E x o j := by
  obtain ⟨t,ht,ha,hr⟩ := short hp h
  obtain ⟨k,eq⟩ := pad_equal (hr.trans he) (ht.le.trans hj)
  rw [eq,add_comm]
  exact ha.join (loop.repeatN k)

omit [Fintype V] in
theorem return_phase (hc : connected E) (hp : 0 < p) (h : link E o x n) :
    ∃ b, link E x o b ∧ n + b ≡ 0 [MOD p] := by
  obtain ⟨a,_,ha⟩ := hc x o
  have l := h.join ha
  refine ⟨a + (n+a)*(p-1),ha.join (l.repeatN _),?_⟩
  rw [←add_assoc, add_comm, ←Nat.mul_succ, show (p - 1).succ = p by omega]
  exact show (n+a)*p%p = 0%p by simp

end Erdos332.Orbit

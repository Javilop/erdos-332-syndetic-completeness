import ClockMove332

/-! # A delayed second one
The collision of two finite records permits moving the second one forward
without changing the exit state. Every event of index below j observed in
the short-gap version remains observable in the delayed version.
-/

noncomputable section
namespace Erdos332.Clock
open Set
open scoped Classical
set_option autoImplicit false

variable {S : Type} (T : Step S) (P : Tests S)

structure Block (j c p : ℕ) where
  x : ℕ
  y : ℕ
  z : ℕ
  b : ℕ
  room : p+j ≤ x
  short : y = x+c
  rise : x < y
  delay : y+j ≤ z
  last : z < b
  exit : ∀ s, read T (double x y) p b s = read T (double x z) p b s
  keep : ∀ s e, e < j → hit T P (double x y) p b s e → hit T P (double x z) p b s e

private theorem synchronize {p a x y z : ℕ} (hpx : p ≤ x) (hxy : x < y)
    (hyz : y ≤ z) (hay : a ≤ y)
    (img : range (read T blank (x+1) y) = range (read T blank a y))
    (eq : read T blank a y = read T blank a z) (s : S) :
    read T (double x y) p y s = read T (double x z) p z s := by
  have hp : ∀ i, p ≤ i → i < y → double x y i = double x z i := by
    intro i _ hi
    simp [double,hi.ne,(hi.trans_le hyz).ne]
  have h₁ : ∀ i, x+1 ≤ i → i < y → double x z i = blank i := by
    intro i hi hu
    simp [double,blank,show i ≠ x by omega,(hu.trans_le hyz).ne]
  have h₂ : ∀ i, y ≤ i → i < z → double x z i = blank i := by
    intro i hi hu
    simp [double,blank,show i ≠ x by omega,hu.ne]
  have himg : read T (double x z) p y s ∈ range (read T blank a y) := by
    rw [← img,cut T _ (show p ≤ x+1 by omega) hxy,read_congr T h₁]
    exact mem_range_self _
  obtain ⟨v,hv⟩ := himg
  rw [read_congr T hp,cut T _ (hpx.trans hxy.le) hyz,read_congr T h₂,← hv,
      ← cut T blank hay hyz,eq]

private def record (j a b y : ℕ) :=
  (read T blank a y,read T (single y) y b,
    fun (s : S) (e : Fin j) => hit T P (single y) y b s e.val)

private theorem repeated {C : Type} [Fintype C] (f : ℕ → C) (A J : ℕ) :
    ∃ y z, A ≤ y ∧ y+J ≤ z ∧ z ≤ A + Fintype.card C * J ∧ f y = f z := by
  let M := Fintype.card C
  let pos (i : Fin (M+1)) := A + i.val * J
  obtain ⟨u,v,huv,he⟩ := Fintype.exists_ne_map_eq_of_card_lt (f ∘ pos)
    (by rw [Fintype.card_fin]; exact Nat.lt_succ_self _)
  have pick : ∀ u v : Fin (M+1), u < v → f (pos u) = f (pos v) →
       ∃ y z, A ≤ y ∧ y+J ≤ z ∧ z ≤ A + Fintype.card C * J ∧ f y = f z := by
    intro i l hi hl
    have hu := Nat.mul_le_mul_right J (show i.val+1 ≤ l.val from hi)
    have hv := Nat.mul_le_mul_right J (show l.val ≤ M by omega)
    unfold M at hv
    rw [Nat.succ_mul] at hu
    refine ⟨pos i,pos l,?_,?_,?_,hl⟩ <;> unfold pos <;> omega
  rcases lt_or_gt_of_ne huv with h|h
  · exact pick u v h he
  · exact pick v u h he.symm

/-- The gap c can be fixed independently of j and of the lower cutoff p. -/
theorem move_exists [Fintype S] :
    ∃ R : ℕ, ∀ j c p : ℕ, R < c → Nonempty (Block T P j c p) := by
  obtain ⟨R,hR⟩ := rank_blocks T
  refine ⟨R,fun j c p hc => ?_⟩
  let C := (S → S) × (S → S) × (S → Fin j → Prop)
  let M := Fintype.card C
  obtain ⟨a,b,ha,hb,hr⟩ := hR (p+j+c+M*j+1)
  obtain ⟨y,z,hy,hz,hb',he⟩ := repeated (record T P j a b) (a+c) j
  change z ≤ a+c+M*j at hb'
  let x := y-c
  have hxy : x < y := by unfold x; omega
  have hp : p ≤ x := by unfold x; omega
  have hx : a ≤ x := by unfold x; omega
  have hl : x+1+R ≤ y := by unfold x; omega
  have hyz : y ≤ z := by omega
  have hzb : z ≤ b := by omega
  have h₀ : read T blank a y = read T blank a z := congrArg Prod.fst he
  have h₁ : read T (single y) y b = read T (single z) z b :=
    congrArg (fun r : C => r.2.1) he
  have h₂ : ∀ s e, e < j → hit T P (single y) y b s e → hit T P (single z) z b s e := by
    intro s e hi
    have hh := congrArg (fun r : C => r.2.2 s ⟨e,hi⟩) he
    exact cast hh
  have same := synchronize T hp hxy hyz (by omega : a ≤ y)
    (hr (x+1) y (by omega) hl (by omega)) h₀
  have xy : ∀ i, y ≤ i → i < b → double x y i = single y i := by
    intro i hi _
    simp [double,single,show i ≠ x by omega]
  have xz : ∀ i, z ≤ i → i < b → double x z i = single z i := by
    intro i hi _
    simp [double,single,show i ≠ x by omega]
  refine ⟨⟨x,y,z,b,by omega,by unfold x; omega,hxy,hz,by omega,?_,?_⟩⟩
  · intro s
    rw [cut T _ (by omega : p ≤ y) (by omega : y ≤ b),
      cut T (double x z) (by omega : p ≤ z) hzb,same,
      read_congr T xy,read_congr T xz,h₁]
  · intro s e hi h
    rw [hit_cut T P _ (by omega : p ≤ y) (by omega : y ≤ b)] at h
    rcases h with h|h
    · have hp' : ∀ i, p ≤ i → i < y → double x y i = double x z i := by
        intro i _ hi'
        simp [double,hi'.ne,(hi'.trans_le hyz).ne]
      exact (hit_cut T P _ (by omega : p ≤ y) (by omega : y ≤ b) s e).mpr
        (Or.inl ((hit_congr T P hp' s e).mp h))
    · rw [hit_congr T P xy,same] at h
      rw [hit_cut T P _ (by omega : p ≤ z) hzb,hit_congr T P xz]
      exact Or.inr (h₂ _ _ hi h)

end Erdos332.Clock

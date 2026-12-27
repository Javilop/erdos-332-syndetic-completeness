import SelectPairs332

/-! # Necessity of growing anticipation even for one output bit at a time

The public schedule need not be monotone. Start each slot at a position
of small anticipation. Doubling separation eventually forces every marked
pair into a single slot. Delete the right endpoints of successively wider
selected pairs, preserving their left markers. A fixed width loses only
finitely many slots. The limit still has full differences, and no finite
jump bound can accommodate its infinitely many orphan markers.
-/

noncomputable section
namespace Erdos332.Select
open Set Staircase Anticipation
open scoped Classical
set_option autoImplicit false

/-- The lower-bound promise is much smaller than the full class of
inputs with a fixed positive gap bound. -/
def Full (g : ℕ → ℕ) (a : Tape) :=
  D_A (ones a) = univ ∧ BanachZero (ones a) ∧ a ∈ budget g

def Weak (h g : ℕ → ℕ) (C : ℕ) : Prop :=
  ∃ F : Tape → Tape,
    (∀ a b, Full g a → Full g b → ∀ n, agree (n+h n+1) a b → F a n = F b n) ∧
    ∀ a, Full g a → Selects a (F a) C

variable {u h g : ℕ → ℕ} {K C : ℕ}

theorem weak_of_known (hc : 0 < C) (hs : Known h C) (g : ℕ → ℕ) : Weak h g C := by
  obtain ⟨F,hF,h⟩ := hs
  refine ⟨F,fun a b _ _ n e => hF a b n e n (by omega),fun a ha => h a ⟨hc,?_⟩⟩
  intro z
  rw [ha.1]
  exact ⟨z,mem_univ _,le_rfl,by omega⟩


/-- For the obstruction, permit an arbitrary finite upward bound chosen
separately for each input. Neither returns nor bounded drops are required. -/
def Flexible (h g : ℕ → ℕ) : Prop :=
  ∃ F : Tape → Tape,
    (∀ a b, Full g a → Full g b → ∀ n, agree (n+h n+1) a b → F a n = F b n) ∧
    ∀ a, Full g a → ∃ C x y, Trace a (F a) x y ∧
      (∀ i, y (i+1) + x i ≤ x (i+1) + y i + C) ∧ (∀ B, ∃ i, x i+B < y i)

theorem flexible_of_weak (hw : Weak h g C) : Flexible h g := by
  obtain ⟨F,hr,hs⟩ := hw
  refine ⟨F,hr,fun a ha => ?_⟩
  obtain ⟨x,y,hxy⟩ := hs a ha
  exact ⟨C,x,y,hxy.toTrace,fun i => (hxy.change i).1,hxy.high⟩

private def Fast (u : ℕ → ℕ) := ∀ i, 2*(u i+1+i)+i < u (i+1)

private theorem fast_spacing (hs : Spacing h g K u) :
    ∃ v, Spacing h g K v ∧ Fast v := by
  let idx : ℕ → ℕ := Nat.rec 0 fun i r => 2*(u r+1+i)+K+3*i+3
  let v (i : ℕ) := u (idx i)
  have succ (i : ℕ) : idx (i+1) = 2*(v i+1+i)+K+3*i+3 := rfl
  have large (i : ℕ) : 2*(v i+1+i)+K+3*i+3 ≤ v (i+1) :=
    (succ i).symm.le.trans ((spacing_mono hs).id_le _)
  have big (i : ℕ) : i ≤ idx i := by
    cases i with
    | zero => omega
    | succ i => have := succ i; omega
  refine ⟨v,⟨fun i => hs.slack (idx i),fun i => ?_,fun i n hn => ?_⟩,fun i => ?_⟩
  · have := large i
    omega
  · have := hs.count (idx i) n hn
    have := big i
    omega
  · have := large i
    omega


/-- R records the slots that have lost their right endpoint. -/
private def code (u : ℕ → ℕ) (R : Set ℕ) : Tape :=
  fun n => decide (∃ i, n = u i ∨ (n = u i + Slots.width 0 i ∧ i ∉ R))

variable {R : Set ℕ}

private theorem bits {x : ℕ} :
    x ∈ ones (code u R) ↔ ∃ i, x = u i ∨ (x = u i + Slots.width 0 i ∧ i ∉ R) := by
  simp [ones,code]

private theorem code_full (hs : Spacing h g K u) (hu : Slots.Apart u 0)
    (clean : ∀ d, ∃ N, ∀ j ≥ N, Slots.width 0 j = d → j ∉ R) :
    Full g (code u R) := by
  have all (z : ℤ) (hz : z ≠ 0) : z ∈ D_A (ones (code u R)) := by
    apply (mem_iff _ _).mpr
    intro N
    obtain ⟨M,hm⟩ := clean z.natAbs
    let j := Nat.pair (z.natAbs-1) (N+M)
    have hj : N+M ≤ j := Nat.right_le_pair _ _
    have hd : Slots.width 0 j = z.natAbs := by
      have := Int.natAbs_pos.mpr hz
      simp [Slots.width,j]
      omega
    have hju : j ≤ u j := (Slots.mono hu).id_le j
    have l : u j ∈ ones (code u R) := bits.mpr ⟨j,Or.inl rfl⟩
    have r : u j + Slots.width 0 j ∈ ones (code u R) :=
      bits.mpr ⟨j,Or.inr ⟨rfl,hm j (by omega) hd⟩⟩
    by_cases h' : 0 < z
    · exact ⟨_,_,r,l,by omega,by omega,by omega⟩
    · exact ⟨_,_,l,r,by omega,by omega,by omega⟩
  have sub : ones (code u R) ⊆ ones (Slots.tape u 0) := by
    intro n hn
    obtain ⟨j,hj⟩ := bits.mp hn
    exact (Slots.mem _ _ _).mpr ⟨j,hj.imp_right And.left⟩
  obtain ⟨hd,hb⟩ := Slots.sparse hs
  refine ⟨eq_univ_of_forall (fun z => ?_),?_,?_⟩
  · by_cases hz : z = 0
    · subst z
      exact zero_mem (all 1 (by decide))
    · exact all z hz
  · intro l
    obtain ⟨L,hL⟩ := hd l
    refine ⟨L,fun N hN z => ?_⟩
    exact (Nat.mul_le_mul_left l (ncard_le_ncard (inter_subset_inter_left _ sub)
      ((finite_Ico _ _).subset inter_subset_right))).trans (hL N hN z)
  · intro N
    exact (ncard_le_ncard (inter_subset_inter_left _ sub)
      ((finite_Iic _).subset inter_subset_right)).trans (hb N)

private theorem matching (hu : Slots.Apart u 0) (hf : Fast u)
    {x y : ℕ → ℕ} {w : Tape} (ht : Trace (code u R) w x y)
    (step : ∀ i, y (i+1) + x i ≤ x (i+1) + y i + C)
    {l : ℕ} (hl : 0 < l) (late : u C ≤ x l) :
    ∃ i, x l = u i ∧ y l = u i + Slots.width 0 i ∧ i ∉ R := by
  have hmax : y l ≤ 2*x l+C := by
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hl.ne'
    change y (j+1) ≤ 2*x (j+1)+C
    have := step j
    have := (ht.pairs j).2.2.2
    omega
  obtain ⟨ha,hb,hab,_⟩ := ht.pairs l
  obtain ⟨i,hi⟩ := bits.mp ha
  obtain ⟨j,hj⟩ := bits.mp hb
  have h₁ : Slots.atPair u 0 i (x l) := hi.imp_right And.left
  have h₂ : Slots.atPair u 0 j (y l) := hj.imp_right And.left
  have hci : C ≤ i := by
    by_contra! h
    have := Slots.separate hu h h₁ (b := u C) (Or.inl rfl)
    omega
  rcases lt_trichotomy i j with hij|rfl|hji
  · have := hf i
    have := Slots.width_bounds 0 i
    have := (Slots.mono hu).monotone (show i+1 ≤ j from hij)
    omega
  · exact ⟨i,by omega,by omega,by
      rcases hj with hj|hj
      · omega
      · exact hj.2⟩
  · have := Slots.separate hu hji h₂ h₁
    omega

private theorem finite_clean (M : Finset ℕ) :
    ∀ d, ∃ N, ∀ j ≥ N, Slots.width 0 j = d → j ∉ (M : Set ℕ) := by
  obtain ⟨B,hB⟩ := M.finite_toSet.bddAbove
  exact fun _ => ⟨B+1,fun j hj _ he => (not_lt_of_ge (hB he)) hj⟩

/-- Position a slot far enough into the tail that the rule marks the
left endpoint without being able to inspect its partner. -/
private theorem wide_slot (hu : Slots.Apart u 0) (hf : Fast u)
    {w : Tape} {x y : ℕ → ℕ} (ht : Trace (code u R) w x y)
    (step : ∀ i, y (i+1) + x i ≤ x (i+1) + y i + C)
    (high : ∀ B, ∃ i, x i+B < y i) (B : ℕ) :
    ∃ j, B < Slots.width 0 j ∧ w (u j) = true := by
  obtain ⟨l,hl⟩ := high (y 0+B+C+u C)
  have hl' : 0 < l := by
    by_contra! h
    rw [show l = 0 by omega] at hl
    omega
  have large : u C ≤ x l := by
    obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hl'.ne'
    have h₁ := step i
    have h₂ := (ht.pairs i).2.2.2
    change x (i+1)+ _ < y (i+1) at hl
    change u C ≤ x (i+1)
    omega
  obtain ⟨j,hj,hj',_⟩ := matching hu hf ht step hl' large
  exact ⟨j,by omega,(ht.marks _).mpr ⟨l,Or.inl hj.symm⟩⟩

theorem grows_of_flexible (hg : Grows g) (hs : Flexible h g) : Grows h := by
  by_contra hn
  obtain ⟨K,u,hu⟩ := spacing_of_failure hn hg
  obtain ⟨v,hv,hf⟩ := fast_spacing hu
  have sep : Slots.Apart v 0 := by intro i; have := hv.gap i; omega
  obtain ⟨F,hr,hsel⟩ := hs
  have trial (i : ℕ) (M : Finset ℕ) :
      ∃ j, i+K < Slots.width 0 j ∧ (∀ r ∈ M, r < j) ∧ F (code v M) (v j) = true := by
    obtain ⟨B,hB⟩ := M.finite_toSet.bddAbove
    obtain ⟨C,x,y,t,s,b⟩ := hsel _ (code_full hv sep (finite_clean M))
    obtain ⟨j,hj,mark⟩ := wide_slot sep hf t s b (B+1+i+K)
    have := Slots.width_bounds 0 j
    refine ⟨j,by omega,?_,mark⟩
    intro r hr
    have : r ≤ B := hB hr
    omega
  choose pick picked using trial
  let M : ℕ → Finset ℕ := Nat.rec ∅ fun i r => insert (pick i r) r
  let J (i : ℕ) := pick i (M i)
  have spec := fun i => picked i (M i)
  have inc : StrictMono J := by
    apply strictMono_nat_of_lt_succ
    intro i
    exact (spec (i+1)).2.1 (J i) (Finset.mem_insert_self _ _)
  have prev (i r : ℕ) : r ∈ M i ↔ ∃ k < i, J k = r := by
    induction i with
    | zero => simp [M]
    | succ i ih =>
      change r ∈ insert (J i) (M i) ↔ _
      rw [Finset.mem_insert,ih]
      constructor
      · rintro (e|⟨k,hk,hj⟩)
        · exact ⟨i,by omega,e.symm⟩
        · exact ⟨k,by omega,hj⟩
      · rintro ⟨k,hk,e⟩
        rcases (Nat.le_of_lt_succ hk).eq_or_lt with rfl|hl
        · exact Or.inl e.symm
        · exact Or.inr ⟨k,hl,e⟩
  let R := range J
  have clean : ∀ d, ∃ N, ∀ j ≥ N, Slots.width 0 j = d → j ∉ R := by
    intro d
    refine ⟨J d,?_⟩
    rintro j hj hw ⟨i,rfl⟩
    have := inc.le_iff_le.mp hj
    have hh : i+K < Slots.width 0 (J i) := (spec i).1
    omega
  have full := code_full hv sep clean
  have alive (i : ℕ) : F (code v R) (v (J i)) = true := by
    rw [hr _ _ full (code_full hv sep (finite_clean (M i))) _ _,(spec i).2.2]
    intro m hm
    have left (r : ℕ) (he : m = v r + Slots.width 0 r) : r < J i := by
      have := hv.slack (J i)
      rcases lt_trichotomy r (J i) with h'|h'|h'
      · exact h'
      · subst r
        have hh : i+K < Slots.width 0 (J i) := (spec i).1
        omega
      · have := (Slots.mono sep).monotone (show J i+1 ≤ r from h')
        have := hv.gap (J i)
        omega
    apply Bool.eq_iff_iff.mpr
    simp only [code,decide_eq_true_eq]
    apply exists_congr
    intro r
    refine or_congr_right' fun _ => (and_congr_right fun he => ?_)
    apply not_congr
    rw [Finset.mem_coe,prev]
    exact ⟨fun ⟨k,hk⟩ => ⟨k,inc.lt_iff_lt.mp (hk.trans_lt (left _ he)),hk⟩,
      fun ⟨k,_,hk⟩ => ⟨k,hk⟩⟩
  obtain ⟨C,x,y,t,s,_⟩ := hsel _ full
  let i := y (v C) + 1
  have late : y (v C) < v (J i) := (inc.id_le i).trans ((Slots.mono sep).id_le _)
  obtain ⟨l,hl⟩ := (t.marks _).mp (alive i)
  have hl' : v C < l := by
    by_contra! he
    rcases he.eq_or_lt with rfl|hlv
    · have := (t.pairs (v C)).2.2.1
      omega
    · have := (t.pairs l).2.2
      have := t.inc.monotone (show l+1 ≤ v C from hlv)
      have := (t.pairs (v C)).2.2.1
      omega
  obtain ⟨j,hx,hy,hj⟩ := matching sep hf t s (by omega : 0 < l)
    (hl'.le.trans (t.inc.id_le _))
  have a : Slots.atPair v 0 (J i) (v (J i)) := Or.inl rfl
  have b : Slots.atPair v 0 j (v (J i)) := hl.imp (·.trans hx) (·.trans hy)
  rcases lt_trichotomy (J i) j with hs'|e|hs'
  · have := Slots.separate sep hs' a b
    omega
  · exact hj ⟨i,e⟩
  · have := Slots.separate sep hs' b a
    omega

theorem grows_of_weak (hg : Grows g) (hs : Weak h g C) : Grows h :=
  grows_of_flexible hg (flexible_of_weak hs)

end Erdos332.Select

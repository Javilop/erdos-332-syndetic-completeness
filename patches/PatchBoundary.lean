import PatchStrict

namespace Erdos332.Patch
open Set
open scoped Classical
noncomputable section
set_option autoImplicit false

def boundedTest : Set Tape :=
  {x | ∃ k, limited (ones x) k ∧ passes (ones x) k}

theorem boundedTest_eq (x : Tape) :
    x ∈ boundedTest ↔ (∃ k, limited (ones x) k) ∧ x ∈ locus := by
  constructor
  · rintro ⟨k,hk,h⟩
    exact ⟨⟨k,hk⟩,sufficient h⟩
  · rintro ⟨⟨k,hk⟩,h⟩
    exact ⟨k,hk,(classified hk).mp h⟩

def G (P : Set Tape) : Prop :=
  ∃ W : ℕ → Set Tape, (∀ n, IsOpen (W n)) ∧ ∀ x, x ∈ P ↔ ∀ n, x ∈ W n

theorem g_inter {P Q : Set Tape} (p : G P) (q : G Q) : G (P ∩ Q) := by
  obtain ⟨U,hu,h⟩ := p
  obtain ⟨V,hv,h'⟩ := q
  exact ⟨fun n => U n ∩ V n,fun n => (hu n).inter (hv n),fun x => by
    simp only [mem_inter_iff,h,h',forall_and]⟩

theorem g_closed {P : Set Tape} (hp : IsOpen P) : G Pᶜ := by
  let W (b : ℕ) := {x | ¬inside P b x}
  have hw (b : ℕ) : IsOpen (W b) := by
    rw [isOpen_iff_forall_mem_open]
    intro x hx
    refine ⟨_,?_,cylinder_open b x,fun _ _ => rfl⟩
    exact fun y hy h => hx ((inside_iff hy le_rfl).mpr h)
  refine ⟨W,hw,fun x => ?_⟩
  constructor
  · exact fun hn _ h => hn (h x (fun _ _ => rfl))
  · intro hn h
    obtain ⟨b,hb⟩ := has_prefix hp h
    exact hn b hb

def unbounded : Set Tape := {x | ∀ k, often (ones x) (k+1)}

theorem g_unbounded : G unbounded := by
  obtain ⟨e,he⟩ := exists_surjective_nat (ℕ × ℕ)
  refine ⟨fun n => U (e n).1 (e n).2,fun _ => openU _ _,fun x => ?_⟩
  refine ⟨fun h n => h _ _,fun h i N => ?_⟩
  obtain ⟨n,hn⟩ := he (i,N)
  have : x ∈ U (e n).1 (e n).2 := h n
  rw [hn] at this
  exact this

def miss (r : ℕ) : Set Tape :=
  {x | often (ones x) r ∧ x ∉ certificate r}

theorem miss_criterion (x : Tape) (i : ℕ) : x ∈ miss (i+1) ↔
    (∀ n, x ∈ U i n) ∧ ∀ n, x ∈ V i n := by
  constructor
  · rintro ⟨ho,hn⟩
    refine ⟨ho,?_⟩
    by_contra ht
    exact hn ⟨i+1,by omega,le_rfl,ho,(bounded_records x i).mpr ht⟩
  · rintro ⟨ho,hh⟩
    refine ⟨ho,?_⟩
    rintro ⟨r,_,hr,_,M,hM,hc⟩
    apply (bounded_records x i).mp _ hh
    exact ⟨M,hM,fun n F hs hF => hc n F hs (hr.trans hF)⟩

theorem g_miss (r : ℕ) : G (miss r) := by
  cases r with
  | zero =>
    refine ⟨fun _ => Set.univ,fun _ => isOpen_univ,fun x => iff_of_true ?_ (fun _ => mem_univ _)⟩
    refine ⟨fun n => ⟨n,le_rfl,Nat.zero_le _⟩,?_⟩
    rintro ⟨k,hk,hk',_⟩
    omega
  | succ i =>
    refine ⟨fun n => U i n ∩ V i n,fun n => (openU i n).inter (openV i n),fun x => ?_⟩
    simp only [miss_criterion,mem_inter_iff,forall_and]

theorem finite_complexity : PiThree boundedTest := by
  let P (t : ℕ) : Set Tape := match t with
    | 0 => unbounded
    | s+1 => (U (Nat.unpair s).1 (Nat.unpair s).2)ᶜ ∩ miss (Nat.unpair s).1
  have gp (t : ℕ) : G (P t) := by
    cases t with
    | zero => exact g_unbounded
    | succ s => exact g_inter (g_closed (openU _ _)) (g_miss _)
  choose W hw he using gp
  refine ⟨W,hw,fun x => ?_⟩
  constructor
  · intro hn
    by_cases h : ∃ k, limited (ones x) k
    · obtain ⟨k,hk⟩ := h
      obtain ⟨r,_,ho,N,hN⟩ := maximal hk
      refine ⟨Nat.pair r N+1,(he _ x).mp ?_⟩
      simp only [P,Nat.unpair_pair]
      have hno : x ∉ U r N := by
        rintro ⟨n,h1,h2⟩
        exact (Nat.not_lt_of_le (hN n h1)) h2
      exact ⟨hno,ho,fun hp => hn ⟨r,⟨N,hN⟩,hp⟩⟩
    · refine ⟨0,(he 0 x).mp ?_⟩
      intro k N
      by_contra! hno
      exact h ⟨k,N,fun n hN => Nat.le_of_lt_succ (hno n hN)⟩
  · rintro ⟨t,ht⟩ hx
    have h := (he t x).mpr ht
    obtain ⟨⟨k,N,hN⟩,hl⟩ := (boundedTest_eq x).mp hx
    cases t with
    | zero =>
      obtain ⟨n,hn,hh⟩ := (show x ∈ unbounded from h) k N
      exact Nat.not_lt_of_le (hN n hn) hh
    | succ t =>
      let r := (Nat.unpair t).1
      have hm : limited (ones x) r := by
        refine ⟨(Nat.unpair t).2,fun n hn => ?_⟩
        exact le_of_not_gt (fun hh => h.1 ⟨n,hn,hh⟩)
      exact h.2.2 ((classified hm).mp hl)

end
end Erdos332.Patch

import QuotaUniversal

/-! A list preserving all positive recurring differences under a quota. -/
namespace Erdos332.Quota
open Finset
open scoped Classical
set_option autoImplicit false

def repeats (e f : ℕ → ℕ) : Prop :=
  ∀ t j, start t ≤ j → j < start (t+1) → inside e j = f (label t)

theorem repeat_list {A : Set ℕ} (f : ℕ → ℕ) (h : ∀ i, f i ∈ recurrent A) :
    ∃ e : ℕ → ℕ, StrictMono e ∧ Set.range e ⊆ A ∧ repeats e f := by
  have hw (i u : ℕ) : ∃ w : ℕ × ℕ, u ≤ w.1 ∧ w.1 < w.2 ∧ w.1 ∈ A ∧ w.2 ∈ A ∧
      w.2-w.1 = f (label (tick i)) := by
    obtain ⟨hl,hd⟩ := h (label (tick i))
    obtain ⟨x,y,hx,hy,_,huy,hxy⟩ := (mem_iff _ _).mp hd u
    exact ⟨(y,x),huy,by dsimp; omega,hy,hx,by dsimp; omega⟩
  choose pick hp using hw
  let w : ℕ → ℕ × ℕ := Nat.rec (pick 0 0) (fun j p => pick (j+1) (p.2+1))
  let u : ℕ → ℕ := Nat.rec 0 (fun j _ => (w j).2+1)
  have he (j : ℕ) : w j = pick j (u j) := by cases j <;> rfl
  have hx (j : ℕ) : u j ≤ (w j).1 ∧ (w j).1 < (w j).2 ∧ (w j).1 ∈ A ∧
      (w j).2 ∈ A ∧ (w j).2 - (w j).1 = f (label (tick j)) := by
    rw [he j]
    exact hp _ _
  obtain ⟨e,he,hv⟩ := threading w (fun i => (hx i).2.1) (fun i => (hx (i+1)).1)
  refine ⟨e,he,?_,?_⟩
  · rintro _ ⟨n,rfl⟩
    let j := n/2
    have hj : n = 2*j ∨ n = 2*j+1 := by unfold j; omega
    rcases hj with hj|hj
    · rw [hj,(hv j).1]
      exact (hx j).2.2.1
    rw [hj,(hv j).2]
    exact (hx j).2.2.2.1
  intro t j hlo hhi
  unfold inside
  rw [(hv j).1,(hv j).2,← tick_block hlo hhi]
  exact (hx j).2.2.2.2

theorem repeat_forces {e f : ℕ → ℕ} {T : Set ℕ} {i : ℕ} (hi : 0 < i)
    (hr : repeats e f) (ht : fits e (quota 2) T) : f i ∉ T := by
  intro hn
  obtain ⟨N,hN⟩ := ht (f i) (8*2) (by decide)
  let t := Nat.pair (i-1) (N+9)
  have ht1 : N+9 ≤ t := Nat.right_le_pair _ _
  have hx : label t = i := by
    unfold label t
    rw [Nat.unpair_pair]
    dsimp
    omega
  have hs : t+1 ≤ start (t+1) := start_strict.id_le _
  obtain ⟨I,hI,hf,hq⟩ := hN (2*start (t+1)) (by omega)
  have hu : I.card ≤ 2*start t + (t+1)*(start t+1) := by
    rw [← hits_full hI (I : Set ℕ) (fun _ => Iff.rfl),start]
    apply many_pairs
    intro j hj hj' ha hb
    have hd := hr t j hj (by rw [start]; exact hj')
    rw [hx] at hd
    exact hf _ ha _ hb (by omega : 2*j < 2*j+1) hd.le (by rw [← hd] at hn; exact hn)
  have hl := margin (by decide : 0 < 2) (show 8*2 ≤ 2*start (t+1) by omega) hq
  rw [start] at hl
  have hp := Nat.mul_le_mul_right (start t) ht1
  nlinarith only [hl,hu,hp,ht1,Nat.zero_le N,Nat.zero_le (N*start t),Nat.zero_le (start t)]

theorem preserving (A : Set ℕ) :
    ∃ e L : ℕ → ℕ, StrictMono e ∧ meets e L A ∧
      (∀ T, fits e L T → recurrent A ⊆ survives T) := by
  by_cases hn : (recurrent A).Nonempty
  · obtain ⟨d,hd⟩ := hn
    let f (i : ℕ) := if i ∈ recurrent A then i else d
    have hh (i : ℕ) : f i ∈ recurrent A := by
      unfold f
      split
      · assumption
      exact hd
    obtain ⟨e,he,ha,hr⟩ := repeat_list f hh
    refine ⟨e,quota 2,he,?_,?_⟩
    · intro k _
      refine ⟨0,fun n _ => ?_⟩
      have hall (i : ℕ) : i ∈ e ⁻¹' A := ha ⟨i,rfl⟩
      have hx : hits (e ⁻¹' A) n = n := by simp [hits,hall]
      rw [hx]
      have hq : quota 2 n ≤ n := by unfold quota; omega
      exact (Nat.mul_le_mul_left k hq).trans (Nat.le_add_right _ _)
    intro T ht x hx
    have hm := repeat_forces hx.1 hr ht
    have heq : f x = x := ite_eq_left hx
    rw [heq] at hm
    exact ⟨hx.1,hm⟩
  exact ⟨id,fun _ => 0,strictMono_id,fun _ _ => ⟨0,by simp⟩,
    fun _ _ x hx => False.elim (hn ⟨x,hx⟩)⟩

theorem universal {ι : Type*} (Q : (ι → Set ℕ) → Prop) (hq : Monotone Q)
    (A : ι → Set ℕ) :
    Q (fun i => recurrent (A i)) ↔ ∃ E L : ι → ℕ → ℕ,
      (∀ i, StrictMono (E i)) ∧ goalTest E L Q ∧ (∀ i, moved (E i) (L i) (A i)) := by
  constructor
  · intro h
    choose E L hc using fun i => preserving (A i)
    refine ⟨E,L,fun i => (hc i).1,?_,fun i => fixed_is_move (hc i).2.1⟩
    intro T ht
    exact hq (show (fun i => recurrent (A i)) ≤ (fun i => survives (T i))
      from fun i => (hc i).2.2 _ (ht i).2) h
  rintro ⟨E,L,he,ht,hm⟩
  exact goal_applies E L he Q ht A hm

end Erdos332.Quota

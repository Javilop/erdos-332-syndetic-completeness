import SelectLimit

/-! Few marks can be seen, uniformly over translations. A marked hit
is coded by one of the first s marks or the unique later mark, and its
offset inside the bounded probe. -/
namespace Erdos332.Quota.Select
open Finset
open scoped Classical
set_option autoImplicit false

noncomputable def reading (e : ℕ → ℕ) (A : Set ℕ) (b t n : ℕ) :=
  hits {j | e j + t ∈ near A b} n

variable {E : Menu} (h : localOnGood E)

theorem later_unique {i s u v n b t : ℕ}
    (hm : StrictMono (E i (full h))) (hi : i ≤ s) (hb : b ≤ s) (hn : n ≤ span s)
    (hu : s ≤ u) (hv : u < v)
    (h1 : t ≤ red h u) (h2 : red h v ≤ E i (full h) n + t + b) : False := by
  have ha := red_spacing h i u v (by omega) hv
  have he := hm.monotone (hn.trans (show span s ≤ span v from
    Nat.pow_le_pow_left (by omega) _))
  omega

theorem marked_bound {i s n b : ℕ} (hm : StrictMono (E i (full h))) (hi : i ≤ s)
    (hb : b ≤ s) (hn : n ≤ span s) (t : ℕ) :
    reading (E i (full h)) (Set.range (red h)) b t n ≤ (s+1)*(b+1) := by
  let e := E i (full h)
  let J := (range n).filter (fun j => e j + t ∈ near (Set.range (red h)) b)
  have he : ∀ j, ∃ r, j ∈ J → e j + t ≤ red h r ∧ red h r ≤ e j + t + b := by
    intro j
    by_cases hj : j ∈ J
    · obtain ⟨x,⟨r,rfl⟩,hl,hr⟩ := (mem_filter.mp hj).2
      exact ⟨r, fun _ => ⟨hl,hr⟩⟩
    exact ⟨0,fun h' => (hj h').elim⟩
  choose r hr using he
  let f (j : ℕ) := (min (r j) s,red h (r j) - (e j + t))
  have hlu {j : ℕ} (hj : j ∈ J) :
      t ≤ red h (r j) ∧ red h (r j) ≤ E i (full h) n + t + b := by
    obtain ⟨hl,hu⟩ := hr j hj
    have hh : e j ≤ E i (full h) n := (hm (mem_range.mp (mem_filter.mp hj).1)).le
    omega
  have hc : J.card ≤ ((range (s+1)) ×ˢ (range (b+1))).card := by
    apply card_le_card_of_injOn f
    · intro j hj
      change j ∈ J at hj
      obtain ⟨_,hu⟩ := hr j hj
      exact mem_product.mpr ⟨mem_range.mpr (show min (r j) s < s+1 by omega),
        mem_range.mpr (show red h (r j) - (e j + t) < b+1 by omega)⟩
    intro j hj k hk heq
    change j ∈ J at hj
    change k ∈ J at hk
    have h1 : min (r j) s = min (r k) s := congrArg Prod.fst heq
    have h2 : red h (r j) - (e j + t) = red h (r k) - (e k + t) := congrArg Prod.snd heq
    have h3 : r j = r k := by
      rcases lt_trichotomy (r j) (r k) with lt|eq|gt
      · exact (later_unique h hm hi hb hn (by omega) lt (hlu hj).1 (hlu hk).2).elim
      · exact eq
      exact (later_unique h hm hi hb hn (by omega) gt (hlu hk).1 (hlu hj).2).elim
    have h4 := (hr j hj).1
    have h5 := (hr k hk).1
    rw [h3] at h4 h2
    exact hm.injective (show e j = e k by omega)
  rw [card_product,card_range,card_range] at hc
  exact hc

theorem reading_union (e : ℕ → ℕ) (A B : Set ℕ) (b t n : ℕ) :
    reading e (A ∪ B) b t n ≤ reading e A b t n + reading e B b t n := by
  unfold reading hits
  refine le_trans (card_le_card ?_) (card_union_le _ _)
  intro j hj
  obtain ⟨h1,h2⟩ := mem_filter.mp hj
  obtain ⟨x,hx,hx1,hx2⟩ := h2
  rcases hx with hx|hx
  · exact mem_union.mpr (Or.inl (mem_filter.mpr ⟨h1,x,hx,hx1,hx2⟩))
  exact mem_union.mpr (Or.inr (mem_filter.mpr ⟨h1,x,hx,hx1,hx2⟩))

def negligible (e : ℕ → ℕ) (A : Set ℕ) : Prop :=
  ∀ b k : ℕ, ∃ N, ∀ n ≥ N, ∀ t, k * reading e A b t n ≤ n

theorem invisible (i : ℕ) (hm : StrictMono (E i (full h))) :
    negligible (E i (full h)) (Set.range (red h)) := by
  intro b k
  let m := i+b+2*k*(b+1)+1
  refine ⟨m^3,fun n hn t => ?_⟩
  obtain ⟨s,h1,h2⟩ := cube n
  have hs : m ≤ s := by
    by_contra hn'
    have hh := Nat.pow_le_pow_left (show s+1 ≤ m by omega) 3
    omega
  unfold m at hs
  have hx := marked_bound h hm (show i ≤ s by omega) (show b ≤ s by omega)
    (show n ≤ span s from h2.le) t
  refine le_trans (Nat.mul_le_mul_left k hx) (le_trans ?_ h1)
  have hl := Nat.mul_le_mul_right (s+1) (show 2*k*(b+1) ≤ s by omega)
  have hr := Nat.mul_le_mul_left s (show s+1 ≤ 2*s by omega)
  have hu := Nat.mul_le_mul_right (s*s) (show 1 ≤ s by omega)
  nlinarith only [hl,hr,hu]

end Erdos332.Quota.Select

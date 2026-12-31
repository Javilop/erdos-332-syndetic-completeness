import LawSite

/-! All panels are specified before the input bits are read. Codes specify
slack between two-site slots. Multiple copies make each individual count long. -/
namespace Erdos332.Quota.Law
set_option autoImplicit false

def left (c : ℕ) := (Nat.unpair c).1
def right (c : ℕ) := (Nat.unpair c).2

theorem digits (x y : ℕ) : left (Nat.pair x y) = x ∧ right (Nat.pair x y) = y := by
  simp [left,right,Nat.unpair_pair]

/-- At gap zero, take two freely spaced sites. -/
def sites (d u c : ℕ) : Cell :=
  let x := u + left c
  [x,x + (if d = 0 then right c + 1 else d)]

theorem sites_sorted (d u c : ℕ) : sortedFrom u (sites d u c) := by
  simp [sortedFrom,sites]
  split <;> omega

theorem realize_pair {d u x y : ℕ} (h : u ≤ x) (g : x < y)
    (hd : d = 0 ∨ y = x + d) : ∃ c, sites d u c = [x,y] := by
  refine ⟨Nat.pair (x-u) (y-x-1),?_⟩
  simp only [sites,(digits _ _).1,(digits _ _).2,List.cons.injEq]
  split <;> exact ⟨by omega,by omega,True.intro⟩

def strip (z : ℕ) : ℕ → ℕ → ℕ → Cell
  | 0, _, _ => []
  | k+1, u, c =>
    let s := sites z u (left c)
    s ++ strip (z+1) k (after u s) (right c)

def block (z k u c : ℕ) : Cell :=
  let s := sites 0 u (left c)
  s ++ strip z k (after u s) (right c)

def cell (z k : ℕ) : ℕ → ℕ → ℕ → Cell
  | 0, _, _ => []
  | n+1, u, c =>
    let s := block z k u (left c)
    s ++ cell z k n (after u s) (right c)

def source (j : ℕ) := left j + 1
def span (j : ℕ) := right j + 1

def pack (t : ℕ) : List ℕ → ℕ → ℕ → Panel
  | [], _, _ => []
  | j :: l, u, c =>
    let s := cell (source j) (span j) t u (left c)
    s :: pack t l (after u s) (right c)

def bank (t c : ℕ) : Panel := pack t (List.range t) t c

theorem strip_shape (z k u c : ℕ) :
    sortedFrom u (strip z k u c) ∧ (strip z k u c).length = 2*k := by
  induction k generalizing z u c with
  | zero => simp [strip,sortedFrom]
  | succ k ih =>
    rw [strip]
    obtain ⟨hs,hl⟩ := ih (z+1) (after u (sites z u (left c))) (right c)
    refine ⟨sorted_join (sites_sorted ..) hs,?_⟩
    rw [List.length_append,hl]
    simp only [sites,List.length_cons,List.length_nil]
    omega

theorem block_shape (z k u c : ℕ) :
    sortedFrom u (block z k u c) ∧ (block z k u c).length = 2*(k+1) := by
  obtain ⟨hs,hl⟩ := strip_shape z k (after u (sites 0 u (left c))) (right c)
  refine ⟨sorted_join (sites_sorted ..) hs,?_⟩
  unfold block
  rw [List.length_append,hl]
  simp only [sites,List.length_cons,List.length_nil]
  omega

theorem cell_shape (z k t u c : ℕ) :
    sortedFrom u (cell z k t u c) ∧ (cell z k t u c).length = t*(2*(k+1)) := by
  induction t generalizing u c with
  | zero => simp [cell,sortedFrom]
  | succ t ih =>
    rw [cell]
    obtain ⟨hs,hl⟩ := ih (after u (block z k u (left c))) (right c)
    refine ⟨sorted_join (block_shape ..).1 hs,?_⟩
    rw [List.length_append,hl,(block_shape ..).2,Nat.succ_mul t,Nat.add_comm]

theorem pack_shape (t : ℕ) (l : List ℕ) (u c : ℕ) :
    sortedFrom u (pack t l u c).flatten ∧ (pack t l u c).length = l.length ∧
    ∀ s ∈ pack t l u c, 2*t ≤ s.length := by
  induction l generalizing u c with
  | nil => simp [pack,sortedFrom]
  | cons j l ih =>
    rw [pack]
    let s := cell (source j) (span j) t u (left c)
    obtain ⟨hs,hl,hk⟩ := ih (after u s) (right c)
    refine ⟨sorted_join (cell_shape ..).1 hs,congrArg Nat.succ hl,?_⟩
    intro w hw
    rcases List.mem_cons.mp hw with hx | hx
    · rw [hx,(cell_shape ..).2,Nat.mul_comm 2 t]
      exact Nat.mul_le_mul_left _ (by omega)
    exact hk w hx

theorem bank_shape (t c : ℕ) :
    sortedFrom t (bank t c).flatten ∧ (bank t c).length = t ∧
    ∀ s ∈ bank t c, 2*t ≤ s.length := by
  unfold bank
  simpa only [List.length_range] using pack_shape t (List.range t) t c

theorem pack_entry {l : List ℕ} {j : ℕ} (hj : j ∈ l) (t u c : ℕ) :
    ∃ v ≥ u, ∃ d, cell (source j) (span j) t v d ∈ pack t l u c := by
  induction l generalizing u c with
  | nil => simp at hj
  | cons x l ih =>
    rw [pack]
    rcases List.mem_cons.mp hj with rfl | hh
    · exact ⟨_,le_rfl,_,List.mem_cons_self⟩
    obtain ⟨v,hv,d,hd⟩ := ih hh (after u (cell (source x) (span x) t u (left c))) (right c)
    exact ⟨v,le_trans (after_ge _ _).le hv,d,List.mem_cons_of_mem _ hd⟩

theorem bank_entry {t z k : ℕ} (hz : 0 < z) (hk : 0 < k)
    (h : Nat.pair (z-1) (k-1) < t) (c : ℕ) :
    ∃ v ≥ t, ∃ d, cell z k t v d ∈ bank t c := by
  obtain ⟨v,hv,d,hd⟩ := pack_entry (List.mem_range.mpr h) t t c
  unfold source span at hd
  rw [(digits _ _).1,(digits _ _).2,Nat.sub_add_cancel hz,Nat.sub_add_cancel hk] at hd
  exact ⟨v,hv,d,hd⟩

end Erdos332.Quota.Law

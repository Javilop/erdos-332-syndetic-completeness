import FixTick

/-! Decode a depth, a machine, its first success time and a placement.
All queries in a row are fixed independently of the input. -/
namespace Erdos332.Quota.Law.Fixed
set_option autoImplicit false

def serial (t e s c : ℕ) := Nat.pair (Nat.pair t e) (Nat.pair s c)
def validSlot (t e s c : ℕ) : Bool := decide (e < t) && ping e s && decide (c ≤ s)
def fired (n : ℕ) :=
  validSlot (left (left n)) (right (left n)) (left (right n)) (right (right n))
def rank (n : ℕ) : ℕ := if fired n then left (left n) else n+1
def value (n : ℕ) : ℕ := if fired n then right (right n) else 0
def row (n : ℕ) := bank (rank n) (value n)

theorem load {t e s c : ℕ} (ht : e < t) (hs : ping e s = true) (hc : c ≤ s) :
    t ≤ serial t e s c ∧ row (serial t e s c) = bank t c := by
  refine ⟨le_trans (Nat.left_le_pair t e) (Nat.left_le_pair _ _),?_⟩
  simp only [serial,row,rank,value,fired,validSlot,(digits _ _).1,(digits _ _).2]
  simp [ht,hs,hc]

theorem slot {n : ℕ} (h : fired n = true) :
    right (left n) < left (left n) ∧ ping (right (left n)) (left (right n)) = true ∧
    right (right n) ≤ left (right n) := by
  simpa [fired,validSlot,and_assoc] using h

theorem positive_rank (n : ℕ) : 0 < rank n := by
  unfold rank
  split
  next h => exact (Nat.zero_le _).trans_lt (slot h).1
  omega

theorem join_bound {n a : ℕ} (h : left n ≤ a) (g : right n ≤ a) : n ≤ Nat.pair a a := by
  calc
    n = Nat.pair (left n) (right n) := (Nat.pair_unpair n).symm
    _ ≤ Nat.pair a (right n) := (show StrictMono (fun u => Nat.pair u (right n)) from
      fun _ _ ht => Nat.pair_lt_pair_left _ ht).monotone h
    _ ≤ Nat.pair a a := (show StrictMono (Nat.pair a) from
      fun _ _ ht => Nat.pair_lt_pair_right _ ht).monotone g

theorem later (K : ℕ) : ∃ N, ∀ n ≥ N, K < rank n := by
  classical
  let first (e : ℕ) := if h : ∃ s, ping e s = true then Nat.find h else 0
  obtain ⟨T,hT⟩ := ((Set.finite_Iic K).image first).bddAbove
  let L := max K T
  have pairBound (n : ℕ) (h : left n ≤ L) (g : right n ≤ L) :
      n ≤ Nat.pair L L := by
    exact join_bound h g
  refine ⟨Nat.pair (Nat.pair L L) (Nat.pair L L) + K + 1,?_⟩
  intro n hn
  by_contra hb
  have small := le_of_not_gt hb
  unfold rank at small
  split at small
  next f =>
    obtain ⟨he,hp,hc⟩ := slot f
    have hu : left (right n) = first (right (left n)) := by
      unfold first
      have hex : ∃ s, ping (right (left n)) s = true := ⟨_,hp⟩
      rw [dite_eq_left hex]
      exact ping_unique hp (Nat.find_spec hex)
    have ht : left (right n) ≤ T := hT ⟨_,he.le.trans small,hu.symm⟩
    have lo := le_max_left K T
    have hi := le_max_right K T
    have l := pairBound (left n) (small.trans lo) (he.le.trans (small.trans lo))
    have r := pairBound (right n) (ht.trans hi) (hc.trans (ht.trans hi))
    have p : n ≤ Nat.pair (Nat.pair L L) (Nat.pair L L) :=
      join_bound l r
    omega
  omega

theorem fixed_sound {a : Tape} {B : Set ℕ} {m : ℕ} (ha : reads a B) (hm : 0 < m)
    (h : clears row a m) : exactWidth B m := by
  by_contra hn
  obtain ⟨C,hC⟩ := ceiling ha hm hn
  obtain ⟨N,hN⟩ := later C
  obtain ⟨n,hn,hw⟩ := h N
  obtain ⟨s,hs,hi⟩ := hC _ (hN n hn).le (value n)
  obtain ⟨v,hv⟩ := hw _ hs
  exact hi v hv

theorem widen {a : Tape} {m : ℕ} (hm : 0 < m) (h : scores row a m) : clears row a m := by
  intro K
  obtain ⟨n,hn,hw⟩ := h K
  refine ⟨n,hn,fun s hs => ⟨0,?_⟩⟩
  have h1 := positive_rank n
  have h2 := (bank_shape (rank n) (value n)).2.2 s hs
  exact level_strict hm (by omega) (hw s hs)

end Erdos332.Quota.Law.Fixed

import SplitDefs

/-! # A periodic witness for the five missing differences 110 through 114
All finite tests are checked by the kernel on the displayed residue list.
-/
namespace Erdos332.Split

def residues : List ℕ :=
  [1,5,17,21,65,69,81,85,257,261,273,277,321,325,337,341,342,
   350,352,376,382,470,478,502,510,854,862,886,894,896,984,990,1014,1022]

def sample : Set ℕ := {a | a % 1024 ∈ residues}

/-- Read the five low binary digits as base-four digits. -/
def low (i : ℕ) : ℕ :=
  i%2 + 4*(i/2%2) + 16*(i/4%2) + 64*(i/8%2) + 256*(i/16%2)

theorem low_eq (i : ℕ) : x i % 1024 = low i := by
  rw [split i,split (i/2),split (i/2/2),split (i/2/2/2),split (i/2/2/2/2)]
  simp only [low, Nat.div_div_eq_div_mul, show 2*2=4 by rfl, show 4*2=8 by rfl,
    show 8*2=16 by rfl, show 16*2=32 by rfl]
  omega

set_option maxHeartbeats 1500000 in
theorem test : ∀ i : Fin 32,
    (low i.val ∈ residues ∨ low (i.val+1) ∈ residues) ∧
    ((1024 - 2*low i.val)%1024 ∈ residues ∨
      (1024 - 2*low (i.val+1))%1024 ∈ residues) := by
  decide +kernel

theorem hits_low (i : ℕ) :
    (x i % 1024 ∈ residues ∨ x (i+1) % 1024 ∈ residues) ∧
    ((1024 - 2*(x i % 1024))%1024 ∈ residues ∨
      (1024 - 2*(x (i+1) % 1024))%1024 ∈ residues) := by
  have a := test ⟨i%32,by omega⟩
  have h : low (i%32) = low i := by unfold low; omega
  have h' : low (i%32+1) = low (i+1) := by unfold low; omega
  simpa only [low_eq,h,h'] using a

theorem minus {t n : ℕ} (ht : t % 1024 = 0) (hn : 2*x n ≤ t)
    (h : (1024-2*(x n % 1024))%1024 ∈ residues) :
    t - 2*x n ∈ sample := by
  have le : x n % 1024 ≤ 341 := by rw [low_eq]; unfold low; omega
  change (t-2*x n)%1024 ∈ residues
  rwa [show (t-2*x n)%1024=(1024-2*(x n % 1024))%1024 by omega]

theorem sample_hits : Hits sample := by
  intro L
  obtain ⟨B,hB⟩ := ((Set.finite_Iic L).image x).bddAbove
  let t := 1024*B
  have ht : t%1024=0 := by unfold t; omega
  have ht' : ∀ i ≤ L, 2*x i ≤ t := by
    intro i hi
    have le : x i ≤ B := hB ⟨i,hi,rfl⟩
    unfold t; omega
  refine ⟨t,?_⟩
  intro i hi
  obtain ⟨a,b⟩ := hits_low i
  constructor
  · simpa only [sample,Set.mem_ofPred_eq, Nat.add_mod, ht,zero_add,Nat.mod_mod] using a
  · rcases b with b|b
    · have l := ht' i (by omega)
      exact ⟨_,minus ht l b,Or.inl (by omega)⟩
    · have l := ht' (i+1) (by omega)
      exact ⟨_,minus ht l b,Or.inr (by omega)⟩

set_option maxHeartbeats 5500000 in
theorem no_pair : ∀ a ∈ residues, ∀ b ∈ residues,
    (a+1024-b)%1024 < 110 ∨ 114 < (a+1024-b)%1024 := by
  decide +kernel

theorem omitted (d : ℤ) (l : 110 ≤ d) (r : d ≤ 114) : d ∉ D_A sample := by
  intro h
  obtain ⟨a,b,ha,hb,_,_,e⟩ := (mem_iff sample d).mp h 0
  have s := no_pair (a%1024) ha (b%1024) hb
  omega

theorem lower : ¬ Width sample 5 := by
  intro h
  obtain ⟨d,hd,l,r⟩ := h 110
  exact omitted d l (by omega) hd

#print axioms low_eq
#print axioms test
#print axioms hits_low
#print axioms minus
#print axioms sample_hits
#print axioms no_pair
#print axioms omitted
#print axioms lower

end Erdos332.Split

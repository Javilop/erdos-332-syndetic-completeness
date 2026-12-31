import CoreTail

/-! Arbitrarily long missed intervals, with the successful pair forced outside the determining run. -/
namespace Erdos332.Probe
open Set Erdos332.Patch
open scoped Classical
noncomputable section
set_option autoImplicit false

def edge : ℕ → ℕ
  | 0 => 0
  | k+1 => 3^k + edge k

theorem edge_info (k : ℕ) : edge k ∈ fan 0 k ∧ 2*edge k+1 = 3^k ∧ k ≤ edge k := by
  induction k with
  | zero => exact ⟨startFan 0 0,rfl,Nat.zero_le _⟩
  | succ k ih =>
    refine ⟨⟨edge k,ih.1,Or.inr ⟨Nat.zero_le _,rfl⟩⟩,?_,?_⟩
    · rw [edge,pow_succ]
      omega
    · have hp : k < 3^k := Nat.lt_pow_self (by decide : 1 < 3)
      rw [edge]
      omega

def tri (L : ℕ) : Set ℕ := {0,L,2*L+1}

theorem tri_ok {k : ℕ} (hk : 2 ≤ k) :
    eligible 2 (tri (edge k)) ∧ eligible 1 {0,edge k} := by
  obtain ⟨hc,he,hk'⟩ := edge_info k
  let L := edge k
  have hl : 2 ≤ L := hk.trans hk'
  have hc' : L ∈ C := by rw [C_eq]; exact ⟨k,hc⟩
  have h0 : 0 ∈ C := by rw [C_eq]; exact ⟨0,startFan _ _⟩
  have ht : 2*L+1 ∈ C := by
    rw [C_eq,show 2*L+1=3^k from he]
    exact ⟨k+1,0,startFan 0 k,Or.inr ⟨Nat.zero_le _,by simp⟩⟩
  have h2 : (0:ℕ) ∈ tri L := by simp [tri]
  have h3 : L ∈ tri L := by simp [tri]
  have h4 : 2*L+1 ∈ tri L := by simp [tri]
  constructor
  · refine ⟨by simp [tri],?_,?_,L,by omega,?_⟩
    · intro a ha
      simp only [tri,mem_insert_iff,mem_singleton_iff] at ha
      rcases ha with rfl|rfl|rfl <;> assumption
    · have hcard := ncard_insert_le 0 ({L,2*L+1} : Set ℕ)
      have hcap := ncard_insert_le L ({2*L+1} : Set ℕ)
      rw [ncard_singleton] at hcap
      change (insert 0 ({L,2*L+1} : Set ℕ)).ncard ≤ _
      omega
    · intro i hi
      rcases show i=0 ∨ i=1 by omega with rfl|rfl
      · exact ⟨0,h2,by simpa using h3⟩
      · exact ⟨L,h3,by rwa [show L+(L+1)=2*L+1 by omega]⟩
  · refine ⟨by simp,?_,?_,L,by omega,?_⟩
    · intro a ha
      simp only [mem_insert_iff,mem_singleton_iff] at ha
      rcases ha with rfl|rfl <;> assumption
    · simpa using ncard_insert_le 0 ({L} : Set ℕ)
    · intro i hi
      have : i = 0 := by omega
      exact ⟨0,by simp,by simp [this,L]⟩

theorem passes_two {L : ℕ} (hL : 0 < L) :
    ∃ A : Set ℕ, exactInput (L+1) A ∧ two A (tests 2) ∧
        ∀ x ∈ A, ∀ y ∈ A, x < y → y-x < L ∨ 2*L ≤ y-x := by
  let T := Ico L (2*L)
  obtain ⟨A,hc,ha,hr⟩ := exact_slots (finite_room (finite_Ico L (2*L)))
  have out : ∀ x ∈ A, ∀ y ∈ A, x < y → y-x < L ∨ 2*L ≤ y-x := by
    intro x hx y hy hl
    have := ha (y-x) ⟨by omega,x,hx,by rwa [show x+(y-x)=y by omega]⟩
    rw [mem_Ico] at this
    omega
  have short : ¬run (L+1) T := by
    rintro ⟨d,hd,h⟩
    have h1 := h 0 (by omega)
    have h2 := h L (by omega)
    simp only [T,mem_Ico] at h1 h2
    omega
  refine ⟨A,⟨hc,controlled short hr,?_⟩,?_,out⟩
  · intro j hj h
    obtain ⟨z,hz,h1,h2⟩ := h L
    obtain ⟨x,y,hx,hy,_,_,he⟩ := (mem_iff _ _).mp hz 0
    have := out y hy x hx (by omega)
    omega
  · rintro F ⟨_,_,d,hd,h⟩
    have hex : ∃ x ∈ F, ∃ y ∈ F, x < y ∧ y-x ∉ T := by
      by_contra hn
      have ht : trapped T F := fun _ hx _ hy hl =>
        Classical.byContradiction fun hm => hn ⟨_,hx,_,hy,hl,hm⟩
      obtain ⟨_,x,hx,hx'⟩ := h 0 (by decide)
      obtain ⟨_,y,hy,hy'⟩ := h 1 (by decide)
      have hs : ∀ a ∈ F, ∀ b ∈ F, a < b → L ≤ b-a ∧ b-a < 2*L :=
        fun _ ha _ hb hl => ht _ ha _ hb hl
      have hxx := hs _ hx _ hx' (by omega)
      have hyy := hs _ hy _ hy' (by omega)
      rcases lt_trichotomy x y with he | he | he
      · have hxy := hs _ hx _ hy he
        have := hs _ hx _ hy' (by omega)
        omega
      · have := hs _ hx' _ hy' (by omega)
        omega
      · have hyx := hs _ hy _ hx he
        have := hs _ hy _ hx' (by omega)
        omega
    obtain ⟨x,hx,y,hy,hl,hn⟩ := hex
    obtain ⟨a,b,ha',hb',_,hbx,he⟩ := (mem_iff _ _).mp (hr _ (by omega) hn) x
    exact ⟨b-x,x,hx,y,hy,hl,by rwa [show b-x+x=b by omega],
      by rwa [show b-x+y=a by omega]⟩

theorem escape (k : ℕ) (hk : 2 ≤ k) :
    let L := edge k
    ∃ A : Set ℕ, exactInput (L+1) A ∧ ¬two A (digitTests 1) ∧ two A (tests 2) ∧
      eligible 2 (tri L) ∧ hit A (tri L) ∧
      (∀ a ∈ A, ∀ b ∈ A, a < b → b-a < L ∨ 2*L ≤ b-a) ∧
      ∀ t : ℕ, ∀ x ∈ tri L, ∀ y ∈ tri L, x < y → t+x ∈ A → t+y ∈ A → x = 0 ∧ y = 2*L+1 := by
  let L := edge k
  have hL : 2 ≤ L := hk.trans (edge_info k).2.2
  obtain ⟨h3,h1⟩ := tri_ok hk
  obtain ⟨A,he,h,out⟩ := passes_two (show 0 < L by omega)
  refine ⟨A,he,?_,h,h3,h _ ((eligible_iff _ _).mp h3).1,out,?_⟩
  · intro small
    obtain ⟨t,x,hx,y,hy,l,ha,hb⟩ := small _ ((eligible_iff _ _).mp h1)
    have := out _ ha _ hb (by omega)
    simp only [mem_insert_iff,mem_singleton_iff] at hx hy
    change x=0 ∨ x=L at hx
    change y=0 ∨ y=L at hy
    omega
  · intro t x hx y hy l ha hb
    have := out _ ha _ hb (by omega)
    change x ∈ tri L at hx
    change y ∈ tri L at hy
    simp only [tri,mem_insert_iff,mem_singleton_iff] at hx hy
    change x=0 ∧ y=2*L+1
    omega

end
end Erdos332.Probe

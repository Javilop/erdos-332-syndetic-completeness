import Criterion

/- A parity condition on single entries, with the exact upper bound five. -/
namespace Erdos332
namespace Odd

inductive Digits : ℕ → Bool → Prop
  | start : Digits 0 false
  | low {x p} : Digits x p → Digits (4*x) p
  | high {x p} : Digits x p → Digits (4*x+1) (!p)

def Pair (n : ℤ) (p q : Bool) : Prop :=
  ∃ x y : ℕ, Digits x p ∧ Digits y q ∧ (x : ℤ) - 2*y = n

variable {n : ℤ} {p q : Bool}

theorem shift00 (a : Pair n p q) : Pair (4*n) p q := by
  obtain ⟨x,y,hx,hy,e⟩ := a
  exact ⟨_,_,hx.low,hy.low,by omega⟩

theorem shift10 (a : Pair n p q) : Pair (4*n+1) (!p) q := by
  obtain ⟨x,y,hx,hy,e⟩ := a
  exact ⟨_,_,hx.high,hy.low,by omega⟩

theorem shift01 (a : Pair n p q) : Pair (4*n-2) p (!q) := by
  obtain ⟨x,y,hx,hy,e⟩ := a
  exact ⟨_,_,hx.low,hy.high,by omega⟩

theorem shift11 (a : Pair n p q) : Pair (4*n-1) (!p) (!q) := by
  obtain ⟨x,y,hx,hy,e⟩ := a
  exact ⟨_,_,hx.high,hy.high,by omega⟩

theorem expansion (n : ℤ) : ∃ p q, Pair n p q := by
  suffices ∀ b : ℕ, ∀ m : ℤ, m.natAbs ≤ b → ∃ p q, Pair m p q from
    this n.natAbs n le_rfl
  intro b
  induction b with
  | zero =>
    intro m hm
    exact ⟨_,_,_,_,Digits.start,Digits.start,by omega⟩
  | succ b ih =>
    intro m hm
    let a := (m+2) / 4
    have low : 4*a-2 ≤ m := by dsimp [a]; omega
    have high : m ≤ 4*a+1 := by dsimp [a]; omega
    obtain ⟨p,q,h⟩ := ih a (by dsimp [a]; omega)
    rcases (show m = 4*a-2 ∨ m = 4*a-1 ∨ m = 4*a ∨ m = 4*a+1 by omega)
      with e | e | e | e
    · rw [e]; exact ⟨_,_,shift01 h⟩
    · rw [e]; exact ⟨_,_,shift11 h⟩
    · rw [e]; exact ⟨_,_,shift00 h⟩
    · rw [e]; exact ⟨_,_,shift10 h⟩

theorem quartet (a : ℤ) :
    ∃ n : ℤ, Pair n true true ∧ 4*a-2 ≤ n ∧ n ≤ 4*a+1 := by
  obtain ⟨p,q,h⟩ := expansion a
  cases p <;> cases q
  · exact ⟨_,shift11 h,by omega,by omega⟩
  · exact ⟨_,shift10 h,by omega,by omega⟩
  · exact ⟨_,shift01 h,by omega,by omega⟩
  · exact ⟨_,shift00 h,by omega,by omega⟩

theorem linked (a : ℤ) (ha : a % 2 = 0) :
    ∃ p q r, Pair a p q ∧ Pair (a+1) r q := by
  let k := (a+2)/4
  obtain ⟨p,q,h⟩ := expansion k
  rcases (show a = 4*k ∨ a = 4*k-2 by dsimp [k]; omega) with e | e
  · rw [e]
    exact ⟨_,_,_,shift00 h,shift10 h⟩
  · rw [e, show 4*k-2+1 = 4*k-1 by omega]
    exact ⟨_,_,_,shift01 h,shift11 h⟩

theorem aligned (a : ℤ) (ha : a % 2 = 0) :
    ∃ n : ℤ, Pair n true true ∧ 4*a ≤ n ∧ n ≤ 4*a+4 := by
  obtain ⟨p,q,r,h,g⟩ := linked a ha
  cases q
  · cases r
    · exact ⟨_,shift11 g,by omega,by omega⟩
    · exact ⟨_,shift01 g,by omega,by omega⟩
  · cases p
    · exact ⟨_,shift10 h,by omega,by omega⟩
    · exact ⟨_,shift00 h,by omega,by omega⟩

theorem hit (z : ℤ) :
    ∃ n : ℤ, Pair n true true ∧
       ((z ≤ n ∧ n < z+5) ∨ (z ≤ -n ∧ -n < z+5)) := by
  let a := z/4
  rcases (show z = 4*a ∨ z = 4*a+1 ∨ z = 4*a+2 ∨ z = 4*a+3 by
    dsimp [a]; omega) with e | e | e | e
  · by_cases h : a % 2 = 0
    · obtain ⟨n,f,g⟩ := aligned a h
      exact ⟨_,f,by omega⟩
    · obtain ⟨n,f,g⟩ := aligned (-a-1) (by omega)
      exact ⟨_,f,by omega⟩
  · obtain ⟨n,f,g⟩ := quartet (a+1)
    exact ⟨_,f,by omega⟩
  · obtain ⟨n,f,g⟩ := quartet (a+1)
    exact ⟨_,f,by omega⟩
  · obtain ⟨n,f,g⟩ := quartet (-a-1)
    exact ⟨_,f,by omega⟩

def answer (A : Set ℕ) : Prop :=
  ∀ (R N : ℕ), ∃ t : ℕ, N ≤ t ∧
    ∀ x ≤ R, Digits x true → t + x ∈ A ∧ t + 2*x ∈ A

theorem gaps {A : Set ℕ} (h : answer A) :
    ∀ (N : ℕ) (z : ℤ), window A 5 N z := by
  intro N z
  obtain ⟨n,⟨x,y,hx,hy,e⟩,g⟩ := hit z
  obtain ⟨t,ht,u⟩ := h (x+y) N
  have a := (u x (by omega) hx).1
  have b := (u y (by omega) hy).2
  rcases g with g | g
  · exact ⟨_,_,a,b,by omega,by omega,by omega,by omega⟩
  · exact ⟨_,_,b,a,by omega,by omega,by omega,by omega⟩

theorem erdos_332 (A : Set ℕ) (h : answer A) : HasBoundedGaps (D_A A) :=
  (tails_iff A).mp ⟨5, by decide, gaps h⟩

theorem signed {A : Set ℕ} (h : answer A) (hn : Pair n true true) :
    n ∈ D_A A ∧ -n ∈ D_A A := by
  obtain ⟨x,y,hx,hy,e⟩ := hn
  constructor
  · apply (mem_iff A n).mpr
    intro N
    obtain ⟨t,ht,u⟩ := h (x+y) N
    exact ⟨_,_,(u x (by omega) hx).1,(u y (by omega) hy).2,by omega,by omega,by omega⟩
  · apply (mem_iff A (-n)).mpr
    intro N
    obtain ⟨t,ht,u⟩ := h (x+y) N
    exact ⟨_,_,(u y (by omega) hy).2,(u x (by omega) hx).1,by omega,by omega,by omega⟩

theorem five {A : Set ℕ} (h : answer A) (z : ℤ) :
    ∃ d ∈ D_A A, z ≤ d ∧ d < z+5 := by
  obtain ⟨n,t,w⟩ := hit z
  have a := signed h t
  rcases w with b | b
  · exact ⟨_,a.1,b⟩
  · exact ⟨_,a.2,b⟩

def sample : Set ℕ :=
  {z | ∃ k x : ℕ, x < 4^k ∧ Digits x true ∧
       (z = 2*4^k + x ∨ z = 2*4^k + 2*x)}

theorem sample_answer : answer sample := by
  intro R N
  have bound : ∀ k : ℕ, k+1 ≤ 4^k := by
    intro k
    induction k with
    | zero => decide
    | succ k ih => rw [Nat.pow_succ]; omega
  have large := bound (R+N)
  refine ⟨2*4^(R+N), by omega, ?_⟩
  intro x hR h
  exact ⟨⟨R+N,x,by omega,h,Or.inl rfl⟩, ⟨R+N,x,by omega,h,Or.inr rfl⟩⟩

theorem sample_five (z : ℤ) :
    ∃ d ∈ D_A sample, z ≤ d ∧ d < z+5 := five sample_answer z

theorem peel {x : ℕ} (a : Digits x p) :
    ∃ s, (x = 4*s ∧ Digits s p) ∨ (x = 4*s+1 ∧ Digits s (!p)) := by
  cases a with
  | start => exact ⟨0,Or.inl ⟨rfl,Digits.start⟩⟩
  | low h => exact ⟨_,Or.inl ⟨rfl,h⟩⟩
  | high h => exact ⟨_,Or.inr ⟨rfl,by simpa using h⟩⟩

theorem zero_count (a : Digits 0 p) : p = false := by
  generalize e : (0 : ℕ) = x at a
  induction a with
  | start => rfl
  | low h ih => exact ih (by omega)
  | high h ih => omega

theorem span {x k : ℕ} (a : Digits x p) (e : x < 4^k) : 3*x < 4^k := by
  induction k generalizing x p with
  | zero => simp at *; omega
  | succ k ih =>
    rw [Nat.pow_succ] at *
    obtain ⟨s, (⟨t,f⟩|⟨t,f⟩)⟩ := peel a
    · have h := ih f (by omega)
      omega
    · have h := ih f (by omega)
      omega

variable {x y z : ℕ} {r : Bool}

theorem addition (a : Digits x p) (b : Digits y q) (c : Digits z r)
    (e : x + y = z) : r = (p ^^ q) := by
  suffices ∀ m x y z p q r, x+y+z ≤ m →
      Digits x p → Digits y q → Digits z r → x+y=z → r = (p ^^ q) from
    this _ _ _ _ _ _ _ le_rfl a b c e
  intro m
  induction m with
  | zero =>
    intro i j k u v w bound hi hj hk _
    have hu := zero_count (show Digits 0 u from (by rwa [show 0=i by omega]))
    have hv := zero_count (show Digits 0 v from (by rwa [show 0=j by omega]))
    have hw := zero_count (show Digits 0 w from (by rwa [show 0=k by omega]))
    rw [hu,hv,hw]; rfl
  | succ m ih =>
    intro i j k u v w bound hi hj hk sum
    obtain ⟨i',hi'⟩ := peel hi
    obtain ⟨j',hj'⟩ := peel hj
    obtain ⟨k',hk'⟩ := peel hk
    rcases hi' with ⟨ei,fi⟩|⟨ei,fi⟩ <;>
      rcases hj' with ⟨ej,fj⟩|⟨ej,fj⟩ <;>
      rcases hk' with ⟨ek,fk⟩|⟨ek,fk⟩ <;> try omega
    all_goals
      have t := ih i' j' k' _ _ _ (by omega) fi fj fk (by omega)
      revert t; cases u <;> cases v <;> cases w <;> decide

theorem triple (a : Digits x p) (b : Digits y q) (c : Digits z r)
    (e : x+y=2*z) : x = z := by
  suffices ∀ m x y z p q r, x+y+z ≤ m →
      Digits x p → Digits y q → Digits z r → x+y=2*z → x = z from
    this _ _ _ _ _ _ _ le_rfl a b c e
  intro m
  induction m with
  | zero =>
    intro i j k u v w bound
    omega
  | succ m ih =>
    intro i j k u v w bound hi hj hk sum
    obtain ⟨i',hi'⟩ := peel hi
    obtain ⟨j',hj'⟩ := peel hj
    obtain ⟨k',hk'⟩ := peel hk
    rcases hi' with ⟨ei,fi⟩|⟨ei,fi⟩ <;>
      rcases hj' with ⟨ej,fj⟩|⟨ej,fj⟩ <;>
      rcases hk' with ⟨ek,fk⟩|⟨ek,fk⟩ <;> try omega
    all_goals
      have t := ih i' j' k' _ _ _ (by omega) fi fj fk (by omega)
      omega

theorem cross (a : Digits x p) (b : Digits y q) (c : Digits z r)
    (e : x+2*y=2*z) : x = 0 := by
  suffices ∀ m x y z p q r, x+y+z ≤ m →
      Digits x p → Digits y q → Digits z r → x+2*y=2*z → x = 0 from
    this _ _ _ _ _ _ _ le_rfl a b c e
  intro m
  induction m with
  | zero =>
    intro i j k u v w bound
    omega
  | succ m ih =>
    intro i j k u v w bound hi hj hk sum
    obtain ⟨i',hi'⟩ := peel hi
    obtain ⟨j',hj'⟩ := peel hj
    obtain ⟨k',hk'⟩ := peel hk
    rcases hi' with ⟨ei,fi⟩|⟨ei,fi⟩ <;>
      rcases hj' with ⟨ej,fj⟩|⟨ej,fj⟩ <;>
      rcases hk' with ⟨ek,fk⟩|⟨ek,fk⟩ <;> try omega
    all_goals
      have t := ih i' j' k' _ _ _ (by omega) fi fj fk (by omega)
      omega

theorem once (a : Digits x p) (b : Digits y q) (c : Digits z r)
    (e : 2*x+y=z) : x = 0 := by
  suffices ∀ m x y z p q r, x+y+z ≤ m →
      Digits x p → Digits y q → Digits z r → 2*x+y=z → x = 0 from
    this _ _ _ _ _ _ _ le_rfl a b c e
  intro m
  induction m with
  | zero =>
    intro i j k u v w bound
    omega
  | succ m ih =>
    intro i j k u v w bound hi hj hk sum
    obtain ⟨i',hi'⟩ := peel hi
    obtain ⟨j',hj'⟩ := peel hj
    obtain ⟨k',hk'⟩ := peel hk
    rcases hi' with ⟨ei,fi⟩|⟨ei,fi⟩ <;>
      rcases hj' with ⟨ej,fj⟩|⟨ej,fj⟩ <;>
      rcases hk' with ⟨ek,fk⟩|⟨ek,fk⟩ <;> try omega
    all_goals
      have t := ih i' j' k' _ _ _ (by omega) fi fj fk (by omega)
      omega

theorem scale {i j : ℕ} (h : i < j) : 4^i*4 ≤ (4:ℕ)^j := by
  rw [← Nat.pow_succ]
  exact Nat.pow_le_pow_right (by decide) h

theorem same_level {i j k : ℕ} (hx : 2*4^i ≤ x ∧ 3*x < 8*4^i)
    (hy : 2*4^j ≤ y ∧ 3*y < 8*4^j) (hz : 2*4^k ≤ z ∧ 3*z < 8*4^k)
    (he : x+y=2*z) : i = k ∧ j = k := by
  have a : i ≤ k := by
    by_contra h
    have := scale (show k < i by omega)
    omega
  have b : j ≤ k := by
    by_contra h
    have := scale (show k < j by omega)
    omega
  have c := Nat.pow_le_pow_right (by decide : (0:ℕ) < 4) a
  have d := Nat.pow_le_pow_right (by decide : (0:ℕ) < 4) b
  constructor
  · by_contra h
    have := scale (show i < k by omega)
    omega
  · by_contra h
    have := scale (show j < k by omega)
    omega

theorem nz (a : Digits x true) : x ≠ 0 := by
  intro e
  subst x
  have := zero_count a
  contradiction

theorem block (a : Digits x true) (b : Digits y true) (c : Digits z true)
    {i j k : ℕ} (a' : i = x ∨ i = 2*x) (b' : j = y ∨ j = 2*y)
    (c' : k = z ∨ k = 2*z) (sum : i+j=2*k) : i=k := by
  rcases a' with A|A <;> rcases b' with B|B <;> rcases c' with C|C
  · have := triple a b c (by omega)
    omega
  · have := addition a b c.low (by omega)
    contradiction
  · exact (nz a (cross a b c (by omega))).elim
  · exact (nz b (once b a c.low (by omega))).elim
  · exact (nz b (cross b a c (by omega))).elim
  · exact (nz a (once a b c.low (by omega))).elim
  · have := addition a b c (by omega)
    contradiction
  · have := triple a b c (by omega)
    omega

theorem level {v : ℕ} (a : v ∈ sample) :
    ∃ k x i : ℕ, 2*4^k ≤ v ∧ 3*v < 8*4^k ∧ Digits x true ∧
       (i = x ∨ i = 2*x) ∧ v = 2*4^k + i := by
  obtain ⟨k,x,hx,dx,eq⟩ := a
  have := span dx hx
  rcases eq with e|e
  · exact ⟨k,x,x,by omega,by omega,dx,Or.inl rfl,e⟩
  · exact ⟨k,x,2*x,by omega,by omega,dx,Or.inr rfl,e⟩

theorem sample_no_three (a : x ∈ sample) (b : y ∈ sample) (c : z ∈ sample)
    (e : x+y=2*z) : x = z ∧ y = z := by
  obtain ⟨i,u,U,ax,bx,dx,tx,ex⟩ := level a
  obtain ⟨j,v,V,ay,by',dy,ty,ey⟩ := level b
  obtain ⟨k,w,W,az,bz,dz,tz,ez⟩ := level c
  obtain ⟨h,g⟩ := same_level ⟨ax,bx⟩ ⟨ay,by'⟩ ⟨az,bz⟩ e
  subst i
  subst j
  have := block dx dy dz tx ty tz (by omega)
  omega

def residue (v : ℤ) := (v + 2) / 4

def flip (u : Bool) (x : ℤ) : Bool := if x % 2 = 1 then !u else u
def negDigit (v : Bool) (x : ℤ) : Bool := if x % 4 ≥ 2 then !v else v

theorem strip (a : Pair n p q) :
    Pair (residue n) (flip p n) (negDigit q n) := by
  obtain ⟨i,j,hi,hj,e⟩ := a
  obtain ⟨u,hu⟩ := peel hi
  obtain ⟨v,hv⟩ := peel hj
  unfold residue flip negDigit
  rcases hu with ⟨eu,fu⟩ | ⟨eu,fu⟩ <;> rcases hv with ⟨ev,fv⟩ | ⟨ev,fv⟩ <;>
    split_ifs <;> first | omega | exact ⟨u,v,fu,fv,by omega⟩

theorem base_case (h : Pair 0 p q) : p = false ∧ q = false := by
  obtain ⟨i,j,hi,hj,e⟩ := h
  have g := once hj Digits.start hi (by omega)
  subst j
  have f : i = 0 := by omega
  subst i
  exact ⟨zero_count hi, zero_count hj⟩

def Possible : ℕ → ℤ → Bool → Bool → Bool
  | 0, d, p, q => if d = 0 then (!p && !q) else true
  | k+1, d, p, q => Possible k (residue d) (flip p d) (negDigit q d)

theorem necessary (k : ℕ) (h : Pair n p q) : Possible k n p q = true := by
  induction k generalizing n p q with
  | zero =>
    by_cases g : n = 0
    · subst n
      obtain ⟨f,e⟩ := base_case h
      rw [f,e]
      rfl
    · simp [Possible, g]
  | succ k ih => exact ih (strip h)

def Alike : ℕ → ℤ → Bool
  | 0, _ => true
  | k+1, d => if d % 4 = 2 then false else Alike k (residue d)

theorem alike (k : ℕ) (a : Digits x p) (b : Digits y q)
    (e : (x : ℤ) - y = n) : Alike k n = true := by
  induction k generalizing n x y p q with
  | zero => rfl
  | succ k ih =>
    obtain ⟨u,hu⟩ := peel a
    obtain ⟨v,hv⟩ := peel b
    rw [Alike]
    rcases hu with ⟨eu,fu⟩ | ⟨eu,fu⟩ <;> rcases hv with ⟨ev,fv⟩ | ⟨ev,fv⟩
    all_goals
      split
      · omega
      · exact ih fu fv (by unfold residue; omega)

def Check (d : ℤ) : Bool :=
  Possible 7 d true true || Possible 7 (-d) true true ||
  Alike 7 d || ((d % 2 == 0) && Alike 7 (d/2))

theorem check_block (a : Digits x true) (b : Digits y true)
    {i j : ℕ} (a' : i = x ∨ i = 2*x) (b' : j = y ∨ j = 2*y)
    (e : (i : ℤ) - j = n) : Check n = true := by
  rcases a' with A|A <;> rcases b' with B|B
  · have h := alike 7 a b (show (x : ℤ) - y = n by omega)
    simp [Check, h]
  · have h := necessary 7 (show Pair n true true from ⟨x,y,a,b,by omega⟩)
    simp [Check, h]
  · have h := necessary 7 (show Pair (-n) true true from ⟨y,x,b,a,by omega⟩)
    simp [Check, h]
  · have h := alike 7 a b (show (x : ℤ) - y = n/2 by omega)
    have f : n % 2 = 0 := by omega
    simp [Check, h, f]

theorem four_missing {d : ℤ} (lo : 433 ≤ d) (hi : d ≤ 436) :
    d ∉ D_A sample := by
  intro hd
  have bad : Check d = false := by
    rcases (show d=433 ∨ d=434 ∨ d=435 ∨ d=436 by omega) with a|a|a|a <;>
      rw [a] <;> decide
  obtain ⟨m,n,a,b,hm,hn,he⟩ := (mem_iff sample d).mp hd 1000
  obtain ⟨i,u,U,ax,bx,dx,tx,ex⟩ := level a
  obtain ⟨j,v,V,ay,by',dy,ty,ey⟩ := level b
  have eq : i = j := by
    rcases lt_trichotomy i j with g|g|g
    · have h := scale g
      omega
    · exact g
    · have h := scale g
      omega
  subst i
  have good := check_block dx dy tx ty (show (U : ℤ)-V = d by omega)
  rw [good] at bad
  contradiction

theorem sample_minimal {M : ℕ}
    (h : ∀ z : ℤ, ∃ d ∈ D_A sample, z ≤ d ∧ d < z + (M : ℤ)) :
    5 ≤ M := by
  by_contra hn
  obtain ⟨d,a,b,c⟩ := h 433
  exact four_missing b (by omega) a

theorem sample_exact (M : ℕ) :
    (∀ z : ℤ, ∃ d ∈ D_A sample, z ≤ d ∧ d < z + (M : ℤ)) ↔ 5 ≤ M := by
  refine ⟨sample_minimal, ?_⟩
  intro h z
  obtain ⟨d,a,b,c⟩ := sample_five z
  exact ⟨_,a,b,by omega⟩

#print axioms shift00
#print axioms shift10
#print axioms shift01
#print axioms shift11
#print axioms expansion
#print axioms quartet
#print axioms linked
#print axioms aligned
#print axioms hit
#print axioms gaps
#print axioms erdos_332
#print axioms signed
#print axioms five
#print axioms sample_answer
#print axioms sample_five
#print axioms peel
#print axioms zero_count
#print axioms span
#print axioms addition
#print axioms triple
#print axioms cross
#print axioms once
#print axioms scale
#print axioms same_level
#print axioms nz
#print axioms block
#print axioms level
#print axioms sample_no_three
#print axioms strip
#print axioms base_case
#print axioms necessary
#print axioms alike
#print axioms check_block
#print axioms four_missing
#print axioms sample_minimal
#print axioms sample_exact

end Odd
end Erdos332

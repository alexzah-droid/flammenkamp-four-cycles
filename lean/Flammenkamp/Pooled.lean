import Std
namespace Flammenkamp.Pooled

abbrev Table := Nat → Nat → Int
abbrev Cell := Nat × Nat

-- Labels I are the possible side lengths.  X is a signed table.
def total (I : List Nat) (f : Nat → Int) : Int := (I.map f).sum
def row (I : List Nat) (X : Table) (i : Nat) := total I (X i)
def col (I : List Nat) (X : Table) (j : Nat) := total I (fun i => X i j)
def supported (E : List Cell) (X : Table) : Prop :=
  ∀ i j, (i,j) ∉ E → X i j = 0
def balanced (I : List Nat) (X : Table) : Prop :=
  (∀ i, row I X i = 0) ∧ (∀ j, col I X j = 0)
def symmetric (E : List Cell) : Prop :=
  ∀ i j, (i,j) ∈ E → (j,i) ∈ E

-- A certificate lists edges in leaf removal order.
inductive Peels (I : List Nat) : List Cell → Prop where
  | empty : Peels I []
  | left {E : List Cell} {a b : Nat} :
      b ∈ I → (∀ j, (a,j) ∉ E) → Peels I E → Peels I ((a,b)::E)
  | right {E : List Cell} {a b : Nat} :
      a ∈ I → (∀ i, (i,b) ∉ E) → Peels I E → Peels I ((a,b)::E)

private theorem lonely {I : List Nat} (nd : I.Nodup) {f : Nat → Int}
    {k : Nat} (mem : k ∈ I) (rest : ∀ i, i ≠ k → f i = 0) :
    total I f = f k := by
  induction I with
  | nil => simp at mem
  | cons a I ih =>
    obtain ⟨nm, tail⟩ := List.nodup_cons.mp nd
    rcases List.mem_cons.mp mem with e|h
    · subst a
      have aux : ∀ L : List Nat, k ∉ L → total L f = 0 := by
        intro L
        induction L with
        | nil => simp [total]
        | cons b L rec =>
          intro imp
          have ne : b ≠ k := fun he => imp (List.mem_cons.mpr (.inl he.symm))
          have hL := rec (fun hh => imp (List.mem_cons.mpr (.inr hh)))
          simp [total] at hL ⊢
          rw [rest b ne,hL]; simp
      have hz := aux I nm
      simp [total] at hz ⊢
      omega
    · have ne : a ≠ k := fun he => nm (he ▸ h)
      have hz := ih tail h
      simp [total] at hz ⊢
      rw [rest a ne,hz]; simp

variable {E : List Cell} {I : List Nat} {X Y : Table}

theorem forest (nd : I.Nodup) (peel : Peels I E) (sx : supported E X)
    (b : balanced I X) : ∀ i j, X i j = 0 := by
  induction peel with
  | empty => exact fun i j => sx i j (by simp)
  | @left E u v mem no _ ih =>
    have zero : X u v = 0 := by
      have eq := lonely nd (f:=X u) mem (fun j ne => sx u j (by simp [ne,no j]))
      exact eq.symm.trans (b.1 u)
    apply ih
    intro i j out
    by_cases h : (i,j) = (u,v)
    · cases h; exact zero
    · exact sx i j (by simp [h,out])
  | @right E u v mem no _ ih =>
    have zero : X u v = 0 := by
      have eq := lonely nd (f:=fun i => X i v) mem (fun i ne => sx i v (by simp [ne,no i]))
      exact eq.symm.trans (b.2 v)
    apply ih
    intro i j out
    by_cases h : (i,j) = (u,v)
    · cases h; exact zero
    · exact sx i j (by simp [h,out])

theorem ordered (nd : I.Nodup) (peel : Peels I E)
    (sx : supported E X) (sy : supported E Y)
    (r : ∀ i, row I X i = row I Y i) (c : ∀ j, col I X j = col I Y j) :
    X = Y := by
  let Z : Table := fun i j => X i j - Y i j
  have sub (f g : Nat → Int) :
      total I (fun i => f i - g i) = total I f - total I g := by
    clear nd peel r c
    induction I with
    | nil => simp [total]
    | cons a I ih => simp [total] at ih ⊢; omega
  have supp : supported E Z := fun i j h => by simp [Z,sx i j h,sy i j h]
  have bal : balanced I Z := by
    constructor
    · intro i
      exact (sub (X i) (Y i)).trans (by change row I X i - row I Y i = 0; rw [r i]; omega)
    · intro j
      exact (sub (fun i => X i j) (fun i => Y i j)).trans (by change col I X j - col I Y j = 0; rw [c j]; omega)
  funext i j
  have h := forest nd peel supp bal i j
  unfold Z at h
  omega

-- The diagonal of symmTable counts a square twice, once for each side.
def symmTable (X : Table) : Table := fun i j => X i j + X j i
theorem pooled (sym : symmetric E) (sx : supported E X) (sy : supported E Y)
    (skew : ∀ Z : Table, supported E Z → balanced I Z → ∀ i j, Z i j = -Z j i)
    (lengths : ∀ i, row I X i + col I X i = row I Y i + col I Y i) :
    symmTable X = symmTable Y := by
  let Z : Table := fun i j => symmTable X i j - symmTable Y i j
  have s (i j) : Z i j = Z j i := by unfold Z symmTable; omega
  have supp : supported E Z := by
    intro i j h
    have rev : (j,i) ∉ E := fun g => h (sym j i g)
    simp [Z,symmTable,sx i j h,sx j i rev,sy i j h,sy j i rev]
  have formula (i : Nat) (L : List Nat) :
      row L Z i = (row L X i + col L X i) - (row L Y i + col L Y i) := by
    induction L with
    | nil => simp [row,col,total]
    | cons a L ih => simp [row,col,total,Z,symmTable] at ih ⊢; omega
  have r (i) : row I Z i = 0 := by rw [formula,lengths]; omega
  have c (j) : col I Z j = 0 := by
    have he : (fun i => Z i j) = Z j := funext (fun i => s i j)
    unfold col
    rw [he]; exact r j
  funext i j
  have h := skew Z supp ⟨r,c⟩ i j
  have hh := s i j
  show symmTable X i j = symmTable Y i j
  unfold Z at h hh
  omega

theorem pooled_forest (nd : I.Nodup) (peel : Peels I E)
    (sym : symmetric E) (sx : supported E X) (sy : supported E Y)
    (lengths : ∀ i, row I X i + col I X i = row I Y i + col I Y i) :
    symmTable X = symmTable Y := by
  apply pooled sym sx sy _ lengths
  intro Z supp bal i j
  have f := forest nd peel supp bal
  rw [f i j,f j i]; simp

-- Each summand is the contribution of one entry to an ordered table.
def hit (a b i j : Nat) : Int := if a = i ∧ b = j then 1 else 0
def hex (a b c d e f : Nat) : Table := fun i j =>
  hit a e i j + hit b f i j + hit c d i j -
  hit a f i j - hit b d i j - hit c e i j

theorem flip (a b c d e f i j : Nat) :
    hex a b c d e f i j = -hex d e f a b c j i := by
  have swap (u v) : hit u v i j = hit v u j i := by simp [hit,and_comm]
  unfold hex
  rw [swap a e, swap b f, swap c d, swap a f, swap b d, swap c e]
  omega

theorem single_hex (a b c : Nat)
    (sym : symmetric E) (sx : supported E X) (sy : supported E Y)
    (span : ∀ Z : Table, supported E Z → balanced I Z →
      ∃ k : Int, ∀ i j, Z i j = k * hex a b c a b c i j)
    (lengths : ∀ i, row I X i + col I X i = row I Y i + col I Y i) :
    symmTable X = symmTable Y := by
  apply pooled sym sx sy _ lengths
  intro Z supp bal i j
  obtain ⟨k,h⟩ := span Z supp bal
  rw [h i j,h j i,flip a b c a b c i j,Int.mul_neg]

-- A positive move of mass three between the extreme parameters
-- cuts the number of possible integer parameters down to four.
theorem interval (lo hi : Int) (capacity : 3 * (hi-lo) ≤ 11) :
    hi-lo+1 ≤ 4 := by omega

#print axioms flip
#print axioms single_hex
#print axioms interval

#print axioms ordered
#print axioms pooled
#print axioms pooled_forest
end Flammenkamp.Pooled

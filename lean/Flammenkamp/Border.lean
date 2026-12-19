import Flammenkamp.Geometry
namespace Flammenkamp.Border

def occurs (P : Pt → Prop) (n E : Nat) : Prop :=
  ∃ i j k l, i < j ∧ j < n ∧ k < l ∧ l < n ∧ (j-i)*(l-k)=E ∧
    P (i,k) ∧ P (i,l) ∧ P (j,k) ∧ P (j,l)

def inside (P : Pt → Prop) : Pt → Prop := fun t => P (t.1+1,t.2+1)
def frame (P : Pt → Prop) (n : Nat) : Prop :=
  P (0,0) ∧ P (0,n+1) ∧ P (n+1,0) ∧ P (n+1,n+1)

variable {P : Pt → Prop} {n : Nat}

theorem border_iff (ht : NoThree P) (h : frame P n) (i j : Nat) (p : P (i,j)) :
    (i=0 ∨ i=n+1) ↔ (j=0 ∨ j=n+1) := by
  obtain ⟨a,b,c,d⟩ := h
  constructor
  · intro side
    apply Classical.byContradiction
    intro ne
    rcases side with rfl | rfl
    · apply ht _ _ _ a b p <;> simp [area] <;> omega
    · apply ht _ _ _ c d p <;> simp [area] <;> omega
  · intro side
    apply Classical.byContradiction
    intro ne
    rcases side with rfl | rfl
    · apply ht _ _ _ a c p <;> simp [area] <;> omega
    · apply ht _ _ _ b d p <;> simp [area] <;> omega

theorem interior (ht : NoThree P) (hc : Covers P (n+2)) (h : frame P n) :
    NoThree (inside P) ∧ Covers (inside P) n := by
  constructor
  · intro a b c ha hb hc' ab ac bc
    have inj (u v : Pt) (ne : u ≠ v) : (u.1+1,u.2+1) ≠ (v.1+1,v.2+1) := by
      intro eq
      simp only [Prod.mk.injEq, Nat.add_right_cancel_iff] at eq
      exact ne (Prod.ext eq.1 eq.2)
    have t := ht _ _ _ ha hb hc' (inj a b ab) (inj a c ac) (inj b c bc)
    have diff (x y : Int) : x+1-(y+1)=x-y := by omega
    simpa [area,diff] using t
  · intro i hi
    obtain ⟨j,k,l,bj,ij,kl,bl,a,b,c,d⟩ := hc (i+1) (by omega)
    have := border_iff ht h _ _ a
    have := border_iff ht h _ _ b
    have := border_iff ht h _ _ c
    refine ⟨j-1,k-1,l-1,by omega,by omega,by omega,by omega,?_⟩
    simp only [inside,Nat.sub_add_cancel (show 1≤k by omega),
      Nat.sub_add_cancel (show 1≤l by omega),Nat.sub_add_cancel (show 1≤j by omega)]
    exact ⟨a,b,c,d⟩

theorem split_areas (ht : NoThree P) (h : frame P n) (E : Nat) :
    occurs P (n+2) E ↔ E=(n+1)*(n+1) ∨ occurs (inside P) n E := by
  constructor
  · rintro ⟨i,j,k,l,ij,bj,kl,bl,eq,a,b,c,d⟩
    have := border_iff ht h _ _ a
    have := border_iff ht h _ _ b
    have := border_iff ht h _ _ c
    by_cases hz : i=0
    · left
      rw [← eq,show j-i=n+1 by omega,show l-k=n+1 by omega]
    · right
      refine ⟨i-1,j-1,k-1,l-1,by omega,by omega,by omega,by omega,?_,?_⟩
      · rw [show j-1-(i-1)=j-i by omega,show l-1-(k-1)=l-k by omega,eq]
      · simp only [inside,Nat.sub_add_cancel (show 1≤k by omega),
          Nat.sub_add_cancel (show 1≤l by omega),Nat.sub_add_cancel (show 1≤j by omega),
          Nat.sub_add_cancel (show 1≤i by omega)]
        exact ⟨a,b,c,d⟩
  · rintro (rfl | ⟨i,j,k,l,ij,bj,kl,bl,eq,a,b,c,d⟩)
    · exact ⟨0,n+1,0,n+1,by omega,by omega,by omega,by omega,rfl,h⟩
    · exact ⟨i+1,j+1,k+1,l+1,by omega,by omega,by omega,by omega,
        by simpa using eq,a,b,c,d⟩

theorem drop_largest (ht : NoThree P) (h : frame P n) (hc : Covers P (n+2))
    (A B : Nat) (lt : A < B) (top : B < (n+1)*(n+1))
    (three : ∀ E, occurs P (n+2) E ↔ E=A ∨ E=B ∨ E=(n+1)*(n+1)) :
    NoThree (inside P) ∧ Covers (inside P) n ∧
    ∀ E, occurs (inside P) n E ↔ E=A ∨ E=B := by
  obtain ⟨nt,cov⟩ := interior ht hc h
  refine ⟨nt,cov,?_⟩
  intro E
  have he := (split_areas ht h E).symm.trans (three E)
  constructor
  · intro here
    have mem := he.mp (Or.inr here)
    obtain ⟨i,j,k,l,ij,bj,kl,bl,eq,_⟩ := here
    have small := Nat.mul_lt_mul_of_lt_of_lt (show j-i<n+1 by omega) (show l-k<n+1 by omega)
    omega
  · intro z
    have mem := he.mpr (by rcases z with t|t <;> omega)
    exact mem.resolve_left (by omega)

#print axioms border_iff
#print axioms interior
#print axioms split_areas
#print axioms drop_largest
end Flammenkamp.Border

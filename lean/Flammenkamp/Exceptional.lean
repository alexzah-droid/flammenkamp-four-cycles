import Flammenkamp.Geometry
namespace Flammenkamp.Exceptional

-- H and W are the sides of the exceptional rectangle.
theorem one_swapped (m a d H W : Nat) (dpos : 0 < d) (lt : a+d < m)
    (prod : (m-a)*(m+a+d) = m*m)
    (hs : H ≤ m+a) (ws : W+a+d ≤ m) :
    H*W < (m-d)*(m-d) := by
  have h1 := Nat.mul_le_mul hs (show W ≤ m-(a+d) by omega)
  have e1 : (m-a)+a=m := by omega
  have e2 : (m-(a+d))+(a+d)=m := by omega
  have e3 : (m-d)+d=m := by omega
  have id : (m+a)*(m-(a+d))+d*d=(m-d)*(m-d) := by grind
  have pos := Nat.mul_pos dpos dpos
  omega

-- At least two nonsquares of area m² cost at least 2d extra units.
theorem two_or_more (m d H W : Nat) (dm : d < m)
    (hs : H+W+2*d ≤ 2*m) :
    H*W ≤ (m-d)*(m-d) ∧
    (H*W = (m-d)*(m-d) → H=m-d ∧ W=m-d) := by
  have sq : (H+W)*(H+W) ≤ (2*(m-d))*(2*(m-d)) :=
    Nat.mul_self_le_mul_self (by omega)
  rw [show (2*(m-d))*(2*(m-d))=4*((m-d)*(m-d)) by grind] at sq
  rcases Nat.le_total H W with le|le
  · obtain ⟨k,eq⟩ := Nat.exists_eq_add_of_le le
    have id : 4*(H*W)+k*k=(H+W)*(H+W) := by grind
    refine ⟨by omega, fun e => ?_⟩
    have hk : k=0 := by
      by_cases h : k=0
      · exact h
      · have := Nat.mul_pos (show k>0 by omega) (show k>0 by omega)
        omega
    have same : H=m-d := by
      rw [show W=H by omega] at e
      exact Nat.mul_self_inj.mp e
    omega
  · obtain ⟨k,eq⟩ := Nat.exists_eq_add_of_le le
    have id : 4*(H*W)+k*k=(H+W)*(H+W) := by grind
    refine ⟨by omega, fun e => ?_⟩
    have hk : k=0 := by
      by_cases h : k=0
      · exact h
      · have := Nat.mul_pos (show k>0 by omega) (show k>0 by omega)
        omega
    have same : H=m-d := by
      rw [show W=H by omega] at e
      exact Nat.mul_self_inj.mp e
    omega

-- The exceptional square and its two flanking rectangles after normalization.
def forced (m a p : Nat) : List Box :=
  [(0,m+p,a,m),(a,m,0,m+p),(p,m+a,p,m+a)]

theorem obstruction (m a p : Nat) (hp : a < p) (pm : p < m)
    {P : Pt → Prop} (ht : NoThree P)
    (h : ∀ z ∈ (forced m a p).flatMap corners, P z) : False := by
  have s1 := h (m+p,a) (by simp [forced,corners])
  have s2 := h (a,m+p) (by simp [forced,corners])
  have s3 := h (p,m+a) (by simp [forced,corners])
  apply ht _ _ _ s1 s2 s3
  · simp; omega
  · simp; omega
  · simp; omega
  · unfold area
    grind

-- Above L(L-1), the excess e is forced to be the least excess d.
theorem only_excess (m d e A L : Nat) (size : L+d=m) (de : d ≤ e)
    (value : A+2*m*e=m*m) (high : L*(L-1) < A) :
    e=d ∧ A+d*d=L*L ∧ d*d<L := by
  have cmp : L*L ≤ L*(L-1)+L := by
    have := Nat.mul_le_mul_left L (show L ≤ L-1+1 by omega)
    rw [Nat.mul_add, Nat.mul_one] at this
    exact this
  have same : e=d := by
    apply Classical.byContradiction
    intro h
    have step := Nat.mul_le_mul_left (2*m) (show d+1 ≤ e by omega)
    rw [Nat.mul_add, Nat.mul_one] at step
    have id : m*m+d*d=L*L+2*m*d := by grind
    omega
  subst e
  have id : A+d*d=L*L := by grind
  exact ⟨rfl,id,by omega⟩

#print axioms only_excess
#print axioms one_swapped
#print axioms two_or_more
#print axioms obstruction
end Flammenkamp.Exceptional

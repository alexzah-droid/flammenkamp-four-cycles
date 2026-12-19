import Std
namespace Flammenkamp.TenCases

-- Arithmetic consequences of the two obstructions in the connectivity theorem.
-- The input for the independent case is normalized by the common area gcd.
def exceptional : List (Nat × Nat × Nat) :=
  [(12,18,36), (24,36,72), (2,8,16), (4,8,32), (2,16,32),
   (4,16,32), (8,16,64), (8,16,128), (8,32,64), (16,32,128)]

theorem distinct : exceptional.length = 10 ∧ exceptional.Nodup := by decide +kernel

theorem dependent {A B C p q i j u v : Nat}
    (pq : q < p) (pos : 0 < q) (ij : i < j) (ip : 0 < i)
    (coprime : Nat.gcd i j = 1) (low : 3 ≤ j)
    (up : 0 < u) (vp : 0 < v) (fit : max u v * p^j ≤ 21)
    (middle : B = u*v*(p*q)^j)
    (small : B*q^i = A*p^i) (large : C*q^j = A*p^j) :
    (A,B,C) ∈ exceptional := by
  have bound : p^j ≤ 21 := by
    have := Nat.mul_le_mul_right (p^j) (show 1 ≤ max u v by omega)
    rw [Nat.one_mul] at this
    omega
  have ep : p = 2 := by
    by_cases h : 3 ≤ p
    · have h' := Nat.le_trans (Nat.pow_le_pow_left h 3)
        (Nat.pow_le_pow_right (show p>0 by omega) low)
      omega
    · omega
  have eq : q = 1 := by omega
  subst p q
  have upper : j ≤ 4 := by
    by_cases h : 5 ≤ j
    · have := Nat.pow_le_pow_right (show 2>0 by decide) h
      omega
    · omega
  simp only [Nat.one_pow,Nat.mul_one] at small large middle
  have can : A = B / 2^i := by
    rw [small, Nat.mul_div_cancel _ (Nat.pow_pos (by decide))]
  rw [large, can, middle]
  rcases (show j=3 ∨ j=4 by omega) with rfl | rfl
  · have u2 : u=1 ∨ u=2 := by omega
    have v2 : v=1 ∨ v=2 := by omega
    rcases (show i=1 ∨ i=2 by omega) with rfl|rfl <;>
      rcases u2 with rfl|rfl <;> rcases v2 with rfl|rfl <;> decide +kernel
  · have eu : u=1 := by omega
    have ev : v=1 := by omega
    subst u v
    rcases (show i=1 ∨ i=2 ∨ i=3 by omega) with rfl|rfl|rfl
    · decide +kernel
    · exact ((by decide : Nat.gcd 2 4 ≠ 1) coprime).elim
    · decide +kernel

theorem independent {d e f a b c l g s t : Nat}
    (de : d>e) (ef : e>f) (fp : f>0) (sp : s>0) (tp : t>0)
    (ell : l=Nat.lcm d (Nat.lcm e f))
    (ha : a=l/d) (hb : b=l/e) (hc : c=l/f)
    (nongp : d*f ≠ e*e)
    (height : d*c*s ≤ 21) (width : d*d*t ≤ 21)
    (area : g*a*b*c=l*l*a*d*s*t) :
    (g*a,g*b,g*c) ∈ exceptional := by
  have upper : d ≤ 4 := by
    by_cases h : 5 ≤ d
    · have := Nat.mul_le_mul (Nat.mul_le_mul h h) (show 1≤t by omega)
      omega
    · omega
  subst a b c l
  rcases (show d=3 ∨ d=4 by omega) with rfl|rfl
  · have ee : e=2 := by omega
    have ff : f=1 := by omega
    subst e f
    change 3*6*s ≤ 21 at height
    change 3*3*t ≤ 21 at width
    change g*2*3*6 = 6*6*2*3*s*t at area
    change (g*2,g*3,g*6) ∈ exceptional
    have es : s = 1 := by omega
    subst s
    rcases (show t=1 ∨ t=2 by omega) with rfl | rfl
    · rw [show g=6 by omega]; decide +kernel
    · rw [show g=12 by omega]; decide +kernel
  · rcases (show e=2 ∨ e=3 by omega) with rfl|rfl
    · have ff : f=1 := by omega
      subst f
      exact (nongp rfl).elim
    · rcases (show f=1 ∨ f=2 by omega) with rfl|rfl
      · change 4*12*s ≤ 21 at height
        omega
      · change 4*6*s ≤ 21 at height
        omega

#print axioms distinct
#print axioms dependent
#print axioms independent
end Flammenkamp.TenCases

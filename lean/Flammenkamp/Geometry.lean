import Std

namespace Flammenkamp
abbrev Pt := Nat × Nat
abbrev Box := Nat × Nat × Nat × Nat

def corners : Box → List Pt
  | (a,b,c,d) => [(a,c),(a,d),(b,c),(b,d)]

-- Twice the signed area of a triangle, in exact integers.
def area (p q r : Pt) : Int :=
  ((q.1 : Int) - p.1) * ((r.2 : Int) - p.2) -
  ((r.1 : Int) - p.1) * ((q.2 : Int) - p.2)

def NoThree (P : Pt → Prop) : Prop :=
  ∀ p q r, P p → P q → P r → p ≠ q → p ≠ r → q ≠ r → area p q r ≠ 0

def Covers (P : Pt → Prop) (n : Nat) : Prop :=
  ∀ a, a < n → ∃ b c d, b < n ∧ a ≠ b ∧ c < d ∧ d < n ∧
    P (a,c) ∧ P (a,d) ∧ P (b,c) ∧ P (b,d)

-- A point already in ps may be used again by the coverage test.
def allowed (ps : List Pt) (p : Pt) : Bool :=
  ps.all fun q => ps.all fun r =>
    area p q r != 0 || p == q || p == r || q == r

theorem keep {P : Pt → Prop} (ht : NoThree P) {ps : List Pt}
    (hs : ∀ q ∈ ps, P q) {p : Pt} (hp : P p) : allowed ps p = true := by
  simp only [allowed, List.all_eq_true, Bool.or_eq_true, bne_iff_ne, beq_iff_eq]
  intro q hq r hr
  by_cases a : p = q
  · simp [a]
  by_cases b : p = r
  · simp [b]
  by_cases c : q = r
  · simp [c]
  exact Or.inl (Or.inl (Or.inl (ht p q r hp (hs q hq) (hs r hr) a b c)))

end Flammenkamp

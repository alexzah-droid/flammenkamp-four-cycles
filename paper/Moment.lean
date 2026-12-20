import Std
namespace Moment
theorem rectangle (a b c d D : Int) :
 (2*a-D)^2+(2*b-D)^2+(2*c-D)^2+(2*d-D)^2 =
 4*(b-a)*(d-c)+2*((a-c)^2+(b-d)^2+(a+d-D)^2+(b+c-D)^2) := by
  grind

theorem charge (z t : Int) : t^2 ≤ z^2 + max 0 (t^2-z^2) := by omega

theorem capacity (p : Int) (hp : 0 ≤ p) (c : Nat) (hc : c ≤ 2) :
 (c : Int)*p ≤ 2*p := by
  have h : c = 0 ∨ c = 1 ∨ c = 2 := by omega
  rcases h with h | h | h <;> subst c <;> simp <;> omega
end Moment

namespace Moment
theorem exchange (q : Int) : (q+1)^2 - (q-1)^2 = 4*q := by grind
theorem core (q count slack : Nat) (cost : q*count ≤ slack)
    (small : slack < q) : count = 0 := by
  apply Classical.byContradiction
  intro h
  have hh : 1 ≤ count := by omega
  have hh' := Nat.mul_le_mul_left q hh
  omega
end Moment

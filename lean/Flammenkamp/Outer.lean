import Std
namespace Flammenkamp.Outer

-- Coordinates lie between 0 and D, inclusive.
theorem long_sides {D h w : Nat} (bh : h ≤ D) (bw : w ≤ D)
    (large : D * (D - 2) < h * w) :
    D - 1 ≤ h ∧ D - 1 ≤ w := by
  constructor
  · apply Classical.byContradiction; intro hsmall
    have H := Nat.mul_le_mul bw (show h ≤ D - 2 by omega)
    rw [Nat.mul_comm w h] at H
    omega
  · apply Classical.byContradiction; intro wsmall
    have H := Nat.mul_le_mul bh (show w ≤ D - 2 by omega)
    omega

-- At least one of the two reflected placements starts at zero.
theorem reflect {D a h : Nat} (bound : a + h ≤ D) (large : D - 1 ≤ h) :
    a = 0 ∨ D - (a + h) = 0 := by omega

theorem side22 {h w : Nat} (bh : h ≤ 21) (bw : w ≤ 21)
    (large : 399 < h * w) :
    (h = 20 ∧ w = 20 ∧ h*w = 400) ∨
    (((h = 20 ∧ w = 21) ∨ (h = 21 ∧ w = 20)) ∧ h*w = 420) ∨
    (h = 21 ∧ w = 21 ∧ h*w = 441) := by
  obtain ⟨hl, wl⟩ := long_sides bh bw large
  rcases (show h=20 ∨ h=21 by omega) with rfl|rfl <;>
    rcases (show w=20 ∨ w=21 by omega) with rfl|rfl <;> decide

#print axioms long_sides
#print axioms reflect
#print axioms side22
end Flammenkamp.Outer

import Std
namespace Flammenkamp.TwoAreas

-- One layer represents the counts of ordered shapes with one fixed area.
-- At each height (width) there is at most one possible width (height).
structure Layer (A : Nat) where
  row : Nat → Nat
  col : Nat → Nat
  fromRow : ∀ h, row h ≠ 0 → ∃ w, h*w = A
  fromCol : ∀ w, col w ≠ 0 → ∃ h, h*w = A
  agree : ∀ h w, h*w = A → row h = col w

variable {A B : Nat}

private theorem next_height (ha : 0 < A) (hab : A < B)
    (x x' : Layer A) (y y' : Layer B)
    (rows : ∀ h, x.row h + y.row h = x'.row h + y'.row h)
    (cols : ∀ w, x.col w + y.col w = x'.col w + y'.col w)
    (h : Nat) (ne : x.row h ≠ x'.row h) :
    ∃ k, h < k ∧ k ≤ B ∧ x.row k ≠ x'.row k := by
  have ex : ∃ w, h*w=A := by
    by_cases z : x.row h = 0
    · exact x'.fromRow h (by omega)
    · exact x.fromRow h z
  obtain ⟨w, hw⟩ := ex
  have h1 := x.agree h w hw
  have h2 := x'.agree h w hw
  have col := cols w
  have ex' : ∃ k, k*w=B := by
    by_cases z : y.col w = 0
    · exact y'.fromCol w (by omega)
    · exact y.fromCol w z
  obtain ⟨k, kw⟩ := ex'
  have klt : h < k := by
    apply Classical.byContradiction
    intro hn
    have := Nat.mul_le_mul_right w (show k ≤ h by omega)
    omega
  have wpos : 0 < w := by
    by_cases z : w = 0
    · simp [z] at hw
      omega
    · omega
  have kle := Nat.mul_le_mul_left k (show 1 ≤ w by omega)
  have h3 := y.agree k w kw
  have h4 := y'.agree k w kw
  have row := rows k
  exact ⟨k,klt,by omega,by omega⟩

theorem unique (ha : 0 < A) (hab : A < B)
    (x x' : Layer A) (y y' : Layer B)
    (rows : ∀ h, x.row h + y.row h = x'.row h + y'.row h)
    (cols : ∀ w, x.col w + y.col w = x'.col w + y'.col w) :
    x.row = x'.row ∧ y.row = y'.row := by
  have same (d h : Nat) (dist : B-h ≤ d) : x.row h = x'.row h := by
    induction d generalizing h with
    | zero =>
      apply Classical.byContradiction
      intro ne
      obtain ⟨k,hk,kb,_⟩ := next_height ha hab x x' y y' rows cols h ne
      omega
    | succ d ih =>
      apply Classical.byContradiction
      intro ne
      obtain ⟨k,hk,kb,bad⟩ := next_height ha hab x x' y y' rows cols h ne
      exact bad (ih k (by omega))
  constructor
  · exact funext (fun h => same B h (by omega))
  · funext h
    have := same B h (by omega)
    have := rows h
    omega

#print axioms unique
end Flammenkamp.TwoAreas

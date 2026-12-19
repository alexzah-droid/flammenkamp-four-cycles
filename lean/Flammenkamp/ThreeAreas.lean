import Std
namespace Flammenkamp.ThreeAreas

-- Coefficients in a single orbit of the independent ratios, after translation.
-- a, b and c are signed changes in the three layers at a height.
abbrev Layer := Nat → Nat → Int

structure Margins (a b c : Layer) : Prop where
  row : ∀ i j, a i j + b i j + c i j = 0
  col : ∀ i j, a i j + b (i+1) j + c i (j+1) = 0
  left : ∀ j, b 0 j = 0
  bottom : ∀ i, c i 0 = 0

def potential (b : Layer) (i : Nat) : Nat → Int
  | 0 => 0
  | j+1 => potential b i j + b i j

structure Generates (f a b c : Layer) : Prop where
  bottom : ∀ i, f i 0 = 0
  left : ∀ j, f 0 j = 0
  first : ∀ i j, a i j = f (i+1) j - f i (j+1)
  second : ∀ i j, b i j = f i (j+1) - f i j
  third : ∀ i j, c i j = f i j - f (i+1) j

variable {a b c f : Layer}

theorem generate (h : Margins a b c) : Generates (potential b) a b c := by
  have left (j : Nat) : potential b 0 j = 0 := by
    induction j with
    | zero => rfl
    | succ j ih => rw [potential, ih, h.left, Int.add_zero]
  have third (i j : Nat) : c i j = potential b i j - potential b (i+1) j := by
    induction j with
    | zero => rw [h.bottom, potential, potential, Int.sub_self]
    | succ j ih =>
      have := h.row i j
      have := h.col i j
      rw [potential, potential]
      omega
  refine ⟨fun _ => rfl, left, ?_, ?_, third⟩
  · intro i j
    rw [potential]
    have := third i j
    have := h.row i j
    omega
  · intro i j
    rw [potential]
    omega

theorem unique (h : Generates f a b c) : f = potential b := by
  funext i j
  induction j with
  | zero => exact h.bottom i
  | succ j ih =>
    rw [potential]
    have := h.second i j
    omega

theorem converse (h : Generates f a b c) : Margins a b c := by
  constructor
  · intro i j
    rw [h.first, h.second, h.third]; omega
  · intro i j
    rw [h.first, h.second, h.third]; omega
  · intro j
    rw [h.second, h.left, h.left, Int.sub_self]
  · intro i
    rw [h.third, h.bottom, h.bottom, Int.sub_self]

theorem finite_support (h : Generates f a b c) (N : Nat)
    (hb : ∀ i j, N ≤ i → b i j = 0)
    (hc : ∀ i j, N ≤ j → c i j = 0) :
    ∀ i j, N ≤ i ∨ N ≤ j → f i j = 0 := by
  intro i j either
  rcases either with hi | hj
  · induction j with
    | zero => exact h.bottom i
    | succ j ih =>
      have := hb i j hi
      have := h.second i j
      omega
  · induction i with
    | zero => exact h.left j
    | succ i ih =>
      have := hc i j hj
      have := h.third i j
      omega

-- In a geometric chain of j middle-area entries, reassign each width by i.
def rotate (i j k : Nat) := if k+i<j then k+i else k+i-j

theorem rotate_inverse (i j k : Nat) (h : i < j) (hk : k < j) :
    rotate i j k < j ∧ rotate (j-i) j (rotate i j k) = k ∧
    rotate i j (rotate (j-i) j k) = k := by
  unfold rotate
  grind

def height (u p q j k : Nat) := u * p^k * q^(j-1-k)
def width (v p q j k : Nat) := v * q^k * p^(j-1-k)

theorem constant_product (u v p q j k : Nat) (hk : k < j) :
    height u p q j k * width v p q j k = u*v*p^(j-1)*q^(j-1) := by
  have hp : p^(j-1) = p^k * p^(j-1-k) := by
    rw [← Nat.pow_add, show k+(j-1-k)=j-1 by omega]
  have hq : q^(j-1) = q^k * q^(j-1-k) := by
    rw [← Nat.pow_add, show k+(j-1-k)=j-1 by omega]
  unfold height width
  rw [hp,hq]
  ac_rfl

theorem switch (u v p q i j k : Nat) (hi : i < j) (hk : k < j) :
    let M := u*v*p^(j-1)*q^(j-1)
    let R := height u p q j k * width v p q j (rotate i j k)
    if k+i<j then R*p^i = M*q^i else R*q^(j-i) = M*p^(j-i) := by
  dsimp only
  rw [← constant_product u v p q j k hk]
  unfold rotate width
  split
  · rw [Nat.pow_add]
    have h : p^(j-1-k)=p^(j-1-(k+i))*p^i := by
      rw [← Nat.pow_add, show j-1-(k+i)+i=j-1-k by omega]
    rw [h]
    ac_rfl
  · have h : q^k = q^(k+i-j)*q^(j-i) := by
      rw [← Nat.pow_add, show k+i-j+(j-i)=k by omega]
    have h' : p^(j-1-(k+i-j))=p^(j-1-k)*p^(j-i) := by
      rw [← Nat.pow_add, show j-1-k+(j-i)=j-1-(k+i-j) by omega]
    rw [h,h']
    ac_rfl


-- A finite nonzero chain cannot lose an extreme term to an internal
-- cancellation. This is the one-dimensional support step in the proof.
theorem endpoints (f : Nat → Int) (N : Nat) (zero : f 0 = 0)
    (tail : ∀ i, N ≤ i → f i = 0)
    (ok : Nat → Prop)
    (convex : ∀ a b k, a ≤ k → k ≤ b → ok a → ok b → ok k)
    (valid : ∀ i, f i ≠ f (i+1) → ok i) :
    ∀ i, f (i+1) ≠ 0 → ok i ∧ ok (i+1) := by
  have before (i : Nat) (hi : f (i+1) ≠ 0) : ∃ a, a ≤ i ∧ ok a := by
    induction i with
    | zero =>
      exact ⟨0, Nat.le_refl _, valid 0 (by omega)⟩
    | succ i ih =>
      by_cases h : f (i+1) = f (i+1+1)
      · obtain ⟨a,ha,oa⟩ := ih (by omega)
        exact ⟨a,by omega,oa⟩
      · exact ⟨i+1,Nat.le_refl _,valid _ h⟩
  have after (d i : Nat) (bound : N ≤ i+d) (hi : f i ≠ 0) : ∃ b, i ≤ b ∧ ok b := by
    induction d generalizing i with
    | zero => exact (hi (tail i (by omega))).elim
    | succ d ih =>
      by_cases h : f i = f (i+1)
      · obtain ⟨b,hb,ob⟩ := ih (i+1) (by omega) (by omega)
        exact ⟨b,by omega,ob⟩
      · exact ⟨i,Nat.le_refl _,valid _ h⟩
  intro i hi
  obtain ⟨a,ha,oa⟩ := before i hi
  obtain ⟨b,hb,ob⟩ := after N (i+1) (by omega) hi
  exact ⟨convex a b i ha (by omega) oa ob, convex a b (i+1) (by omega) hb oa ob⟩
#print axioms endpoints

#print axioms generate
#print axioms unique
#print axioms converse
#print axioms finite_support
#print axioms rotate_inverse
#print axioms constant_product
#print axioms switch
end Flammenkamp.ThreeAreas

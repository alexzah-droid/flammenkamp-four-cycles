import Flammenkamp.Rigidity
namespace Flammenkamp

-- Only endpoints close to the midline can account for a shortfall.
def middle (m a x : Nat) : Nat :=
  if m ≤ x+a ∧ x < m+a then weight m x else 0

private theorem sum_middle (m a : Nat) (ha : a ≤ m) :
    ((List.range (2*m)).map (middle m a)).sum = 2*a*a := by
  have l : (List.range (m-a)).map (middle m a) =
      (List.range (m-a)).map (fun _ => 0) := by
    apply List.map_congr_left
    intro x h
    have := List.mem_range.mp h
    simp [middle, show ¬m ≤ x+a by omega]
  have c : (List.range (2*a)).map (fun i => middle m a (m-a+i)) =
      (List.range (2*a)).map (weight a) := by
    apply List.map_congr_left
    intro x h
    have := List.mem_range.mp h
    unfold middle weight
    split <;> omega
  have r : (List.range (m-a)).map (fun i => middle m a (m-a+2*a+i)) =
      (List.range (m-a)).map (fun _ => 0) := by
    apply List.map_congr_left
    intro x h
    simp [middle, show ¬m-a+2*a+x < m+a by omega]
  rw [show 2*m=m-a+2*a+(m-a) by omega,List.range_add,List.range_add,
    List.map_append,List.map_append,List.sum_append,List.sum_append,
    List.map_map,List.map_map]
  simp only [Function.comp_def]
  have zero (xs : List Nat) : (xs.map (fun _ => (0 : Nat))).sum = 0 := by
    induction xs <;> simp_all only [List.map_nil,List.sum_nil,List.map_cons,List.sum_cons,Nat.zero_add]
  rw [l,c,r,weight_sum,zero,Nat.zero_add,Nat.add_zero]

private theorem endpoint (m a x y : Nat) (ord : x < y) (top : y < 2*m) (lg : m-a ≤ y-x) :
    weight m x + weight m y ≤ 2*(y-x) + 2*(middle m a x + middle m a y) := by
  unfold middle weight
  split <;> split <;> omega

def band (m a : Nat) : Box → Prop
  | (x,y,z,t) => x < y ∧ z < t ∧ y < 2*m ∧ t < 2*m ∧ m-a ≤ y-x ∧ m-a ≤ t-z

def semi : Box → Nat
  | (x,y,z,t) => (y-x)+(t-z)

def budget (m a : Nat) (rs : List Box) :=
  ((rs.flatMap rowEnds).map (middle m a)).sum +
  ((rs.flatMap colEnds).map (middle m a)).sum

private theorem bound_cost (m a : Nat) (rs : List Box) (h : ∀ r ∈ rs, band m a r) :
    cost m rs ≤ 2*(rs.map semi).sum + 2*budget m a rs := by
  induction rs with
  | nil => simp [cost,budget]
  | cons r rs ih =>
    obtain ⟨x,y,z,t⟩ := r
    obtain ⟨xy,zt,hy,ht,hx,hz⟩ := h (x,y,z,t) (by simp)
    have old := ih (fun r hr => h r (List.mem_cons_of_mem _ hr))
    have bx := endpoint m a x y xy hy hx
    have bz := endpoint m a z t zt ht hz
    simp only [cost,budget,List.flatMap_cons,rowEnds,colEnds,List.cons_append,
      List.nil_append,List.map_cons,List.sum_cons,semi] at old ⊢
    omega

private theorem rearrange {xs ys : List Nat} (h : xs.Perm ys) (f : Nat → Nat) :
    (xs.map f).sum = (ys.map f).sum := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]
  | swap => simp [Nat.add_left_comm]
  | trans _ _ h1 h2 => exact h1.trans h2

theorem band_bound (m a : Nat) (ha : a ≤ m) (rs : List Box)
    (hx : (rs.flatMap rowEnds).Perm (List.range (2*m)))
    (hy : (rs.flatMap colEnds).Perm (List.range (2*m)))
    (h : ∀ r ∈ rs, band m a r) :
    2*m*m ≤ (rs.map semi).sum + 4*a*a := by
  have b := bound_cost m a rs h
  unfold cost budget at b
  rw [rearrange hx,rearrange hy,rearrange hx,rearrange hy,weight_sum,sum_middle m a ha] at b
  rw [show 4*a*a=2*a*a+2*a*a by grind]
  omega

private theorem constant_semi (m a b : Nat) (rs : List Box)
    (h : ∀ r ∈ rs, semi r + a = 2*m+b) :
    (rs.map semi).sum + rs.length*a = rs.length*(2*m+b) := by
  induction rs with
  | nil => simp
  | cons x xs ih =>
    have u := h x (by simp)
    have v := ih (fun r hr => h r (List.mem_cons_of_mem _ hr))
    rw [List.map_cons,List.sum_cons,List.length_cons,Nat.add_mul,Nat.add_mul]
    omega

theorem uniform_bound (m a b : Nat) (ha : a ≤ m) (rs : List Box) (len : rs.length = m)
    (hx : (rs.flatMap rowEnds).Perm (List.range (2*m)))
    (hy : (rs.flatMap colEnds).Perm (List.range (2*m)))
    (h : ∀ r ∈ rs, band m a r) (hs : ∀ r ∈ rs, semi r + a = 2*m+b) :
    m*(a-b) ≤ 4*a*a := by
  have lower := band_bound m a ha rs hx hy h
  have eq := constant_semi m a b rs hs
  rw [len,Nat.mul_add,show m*(2*m)=2*m*m by grind] at eq
  rw [Nat.mul_sub]
  omega

theorem no_near_square (m : Nat) (hm : 4 < m) (rs : List Box) (len : rs.length = m)
    (hx : (rs.flatMap rowEnds).Perm (List.range (2*m)))
    (hy : (rs.flatMap colEnds).Perm (List.range (2*m)))
    (h : ∀ r ∈ rs, band m 1 r) (hs : ∀ r ∈ rs, semi r + 1 = 2*m) :
    False := by
  have le := uniform_bound m 1 0 (by omega) rs len hx hy h hs
  simp at le
  omega

#print axioms band_bound
#print axioms uniform_bound
#print axioms no_near_square
end Flammenkamp

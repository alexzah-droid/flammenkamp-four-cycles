import Flammenkamp.Geometry
namespace Flammenkamp

def weight (m x : Nat) : Nat := (2*m-(2*x+1)) + ((2*x+1)-2*m)
def odds (x : Nat) := 2*x+1

private theorem odd_sum (n : Nat) : ((List.range n).map odds).sum = n*n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ,List.map_append,List.sum_append,ih]
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,odds]
    grind

theorem weight_sum (m : Nat) :
    ((List.range (2*m)).map (weight m)).sum = 2*m*m := by
  have left : (List.range m).map (weight m) = ((List.range m).map odds).reverse := by
    apply List.ext_getElem (by simp)
    intro i hi hj
    rw [List.getElem_map,List.getElem_range,List.getElem_reverse,List.getElem_map,
      List.getElem_range,List.length_map,List.length_range]
    simp only [List.length_map,List.length_range] at hi
    unfold odds weight
    omega
  have right : (List.range m).map (fun i => weight m (m+i)) = (List.range m).map odds := by
    apply List.map_congr_left
    intro i hi
    unfold odds weight
    omega
  rw [show 2*m=m+m by omega,List.range_add,List.map_append,List.sum_append,left,
    List.sum_reverse,odd_sum,List.map_map]
  simp only [Function.comp_def]
  rw [right,odd_sum]
  grind

private theorem perm_weight {xs ys : List Nat} (h : xs.Perm ys) (m : Nat) :
    (xs.map (weight m)).sum = (ys.map (weight m)).sum := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]
  | swap => simp [Nat.add_left_comm]
  | trans _ _ h1 h2 => exact h1.trans h2

theorem long_enough (h w m : Nat) (ha : m*(m-1) < h*w) : 2*m ≤ h+w := by
  apply Classical.byContradiction
  intro hsmall
  have d := Nat.mul_self_le_mul_self (show h+w ≤ 2*m-1 by omega)
  have eq : 2*m-1+1=2*m := by omega
  have eq' : m-1+1=m := by omega
  have e : 4*(h*w) ≤ (h+w)*(h+w) := by
    rcases Nat.le_total h w with le|le
    · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le le
      have hh : 4*(h*(h+k))+k*k=(h+(h+k))*(h+(h+k)) := by grind
      omega
    · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le le
      have hh : 4*((w+k)*w)+k*k=((w+k)+w)*((w+k)+w) := by grind
      omega
  have f : (2*m-1)*(2*m-1)=4*(m*(m-1))+1 := by grind
  omega

def rowEnds : Box → List Nat | (a,b,_,_) => [a,b]
def colEnds : Box → List Nat | (_,_,c,d) => [c,d]
def large (m : Nat) : Box → Prop
  | (a,b,c,d) => a < b ∧ c < d ∧ m*(m-1) < (b-a)*(d-c)
def tight (m : Nat) : Box → Prop
  | (a,b,c,d) => a < m ∧ m ≤ b ∧ c < m ∧ m ≤ d ∧ b-a+(d-c) = 2*m
def cost (m : Nat) (rs : List Box) :=
  ((rs.flatMap rowEnds).map (weight m)).sum + ((rs.flatMap colEnds).map (weight m)).sum

private theorem audit (m : Nat) (rs : List Box) (h : ∀ r ∈ rs, large m r) :
    4*m*rs.length ≤ cost m rs ∧
    (cost m rs = 4*m*rs.length → ∀ r ∈ rs, tight m r) := by
  induction rs with
  | nil => simp [cost]
  | cons r rs ih =>
    obtain ⟨a,b,c,d⟩ := r
    obtain ⟨ab,cd,area⟩ := h (a,b,c,d) (by simp)
    have lower := long_enough _ _ m area
    obtain ⟨le,ind⟩ := ih (fun r hr => h r (List.mem_cons_of_mem _ hr))
    have step : cost m ((a,b,c,d)::rs) =
        weight m a + weight m b + weight m c + weight m d + cost m rs := by
      simp only [cost,List.flatMap_cons,rowEnds,colEnds,List.cons_append,List.nil_append,
        List.map_cons,List.sum_cons]
      omega
    rw [step,List.length_cons,Nat.mul_add,Nat.mul_one]
    unfold weight
    constructor
    · omega
    · intro eq x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · unfold tight
        omega
      · exact ind (by omega) x hx

theorem area_rigidity (m : Nat) (rs : List Box) (len : rs.length = m)
    (hx : (rs.flatMap rowEnds).Perm (List.range (2*m)))
    (hy : (rs.flatMap colEnds).Perm (List.range (2*m)))
    (h : ∀ r ∈ rs, large m r) : ∀ r ∈ rs, tight m r := by
  apply (audit m rs h).2
  unfold cost
  rw [perm_weight hx,perm_weight hy,weight_sum,len]
  grind

#print axioms area_rigidity
end Flammenkamp

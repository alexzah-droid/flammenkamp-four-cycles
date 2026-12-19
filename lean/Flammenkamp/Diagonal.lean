import Flammenkamp.Geometry
namespace Flammenkamp.Diagonal

-- A partial list of square origins with two missing rows and columns.
-- We insert the endpoints straight for sums and crossed for differences.
def X (l : List Pt) (x b : Nat) := x :: (x+b) :: l.map Prod.fst
def Y (l : List Pt) (y c : Nat) := y :: (y+c) :: l.map Prod.snd
def U (l : List Pt) (x y b c : Nat) :=
  (x+y) :: (x+b+(y+c)) :: l.map (fun p => p.1+p.2)
def V (m : Nat) (l : List Pt) (x y b c : Nat) :=
  (x+b+(m-y)) :: (x+(m-(y+c))) :: l.map (fun p => p.1+(m-p.2))
def sq (l : List Nat) := (l.map fun t => t^2).sum

private theorem sum_eq {l r : List Nat} (h : l.Perm r) : l.sum = r.sum := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]
  | swap => simp [Nat.add_left_comm]
  | trans _ _ h1 h2 => exact h1.trans h2

private theorem sq_eq {l r : List Nat} (h : l.Perm r) : sq l = sq r :=
  sum_eq (h.map _)

private theorem divmod (m : Nat) (l : List Nat) :
    ∃ a b, l.sum = (l.map (· % m)).sum + m*a ∧
      sq l = sq (l.map (· % m)) + m*b := by
  induction l with
  | nil => exact ⟨0,0,by simp [sq]⟩
  | cons i l ih =>
    obtain ⟨a,b,ha,hb⟩ := ih
    refine ⟨a+i/m,b+i/m*(i+i%m),?_⟩
    have := Nat.mod_add_div i m
    simp only [sq,List.map_cons,List.sum_cons] at hb ⊢
    constructor <;> grind

private theorem pair (m : Nat) (l : List Pt) (bounds : ∀ t ∈ l, t.2 ≤ m) :
    (l.map fun p => p.1+p.2).sum = (l.map Prod.fst).sum + (l.map Prod.snd).sum ∧
    sq (l.map fun p => p.1+p.2) + sq (l.map fun p => p.1+(m-p.2)) +
      2*m*(l.map Prod.snd).sum =
    2*sq (l.map Prod.fst) + 2*sq (l.map Prod.snd) + l.length*m^2 +
      2*m*(l.map Prod.fst).sum := by
  induction l with
  | nil => simp [sq]
  | cons p l ih =>
    obtain ⟨h1,h2⟩ := ih (fun t ht => bounds t (List.mem_cons_of_mem _ ht))
    have step := Nat.sub_add_cancel (bounds p (by simp))
    simp only [sq,List.map_cons,List.sum_cons,List.length_cons] at h2 ⊢
    constructor <;> grind

private theorem complete (m x y b c : Nat) (l : List Pt)
    (bounds : ∀ t ∈ l, t.2 ≤ m) (yc : y+c ≤ m) :
    (U l x y b c).sum = (X l x b).sum + (Y l y c).sum ∧
    sq (U l x y b c) + sq (V m l x y b c) + 2*m*(Y l y c).sum =
    2*sq (X l x b) + 2*sq (Y l y c) + (l.length+2)*m^2 +
    2*m*(X l x b).sum + 2*b*c := by
  obtain ⟨h1,h2⟩ := pair m l bounds
  have t := Nat.sub_add_cancel yc
  have s := Nat.sub_add_cancel (show y ≤ m by omega)
  simp only [sq,U,V,X,Y,List.map_cons,List.sum_cons] at h2 ⊢
  constructor <;> grind

-- Once the four projected lists are permutations, the two moment
-- obstructions follow. The product condition cancels the crossed term.
theorem moments (m x y b c : Nat) (l : List Pt)
    (bounds : ∀ t ∈ l, t.2 ≤ m) (yc : y+c ≤ m) (div : m ∣ b*c)
    (hx : (X l x b).Perm (List.range m)) (hy : (Y l y c).Perm (List.range m))
    (hu : ((U l x y b c).map (· % m)).Perm (List.range m))
    (hv : ((V m l x y b c).map (· % m)).Perm (List.range m)) :
    m ∣ (List.range m).sum ∧ m ∣ 2*sq (List.range m) := by
  obtain ⟨sum,eq⟩ := complete m x y b c l bounds yc
  obtain ⟨a,d,ha,hd⟩ := divmod m (U l x y b c)
  obtain ⟨_,e,_,he⟩ := divmod m (V m l x y b c)
  have length := hx.length_eq
  simp only [X,List.length_cons,List.length_map,List.length_range] at length
  rw [sum_eq hx,sum_eq hy] at sum
  rw [sum_eq hx,sum_eq hy,sq_eq hx,sq_eq hy,length] at eq
  rw [sum_eq hu,sum] at ha
  rw [sq_eq hu] at hd
  rw [sq_eq hv] at he
  refine ⟨⟨a,by omega⟩,?_⟩
  obtain ⟨q,hq⟩ := div
  have add : m ∣ 2*sq (List.range m)+m*(m^2+2*q) := by
    refine ⟨d+e,?_⟩
    rw [Nat.mul_add m d e,show m*(m^2+2*q)=m*m^2+2*b*c by grind]
    omega
  exact (Nat.dvd_add_iff_left (Nat.dvd_mul_right m (m^2+2*q))).mpr add


private theorem triangle (k : Nat) :
    (List.range (2*k)).sum + k = 2*k*k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [show 2*(k+1)=2*k+1+1 by omega,List.range_succ,List.range_succ,
      List.sum_append,List.sum_append]
    simp only [List.sum_cons,List.sum_nil,Nat.add_zero]
    grind

private theorem squares (t : Nat) :
    2*sq (List.range (3*t)) + 9*t^2 = 18*t^3+t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [show 3*(t+1) = 3*t+1+1+1 by omega,List.range_succ,List.range_succ,List.range_succ]
    simp only [sq,List.map_append,List.sum_append,List.map_cons,List.map_nil,List.sum_cons,
      List.sum_nil,Nat.add_zero] at ih ⊢
    grind

theorem exclusions (m : Nat) (hm : 0 < m)
    (divs : m ∣ (List.range m).sum ∧ m ∣ 2*sq (List.range m)) :
    ¬2 ∣ m ∧ ¬3 ∣ m := by
  constructor
  · rintro ⟨k,rfl⟩
    have dd : 2*k ∣ (List.range (2*k)).sum + k := by
      rw [triangle]
      exact Nat.dvd_mul_right _ _
    have := Nat.le_of_dvd (show 0<k by omega) ((Nat.dvd_add_iff_right divs.1).mpr dd)
    omega
  · rintro ⟨k,rfl⟩
    have dd := Nat.dvd_add divs.2 (show 3*k ∣ 9*k^2 from ⟨3*k,by grind⟩)
    rw [squares] at dd
    have dk : 3*k ∣ k := (Nat.dvd_add_iff_right
       (show 3*k ∣ 18*k^3 from ⟨6*k^2,by grind⟩)).mpr dd
    have := Nat.le_of_dvd (show 0<k by omega) dk
    omega

#print axioms exclusions
#print axioms moments
end Flammenkamp.Diagonal

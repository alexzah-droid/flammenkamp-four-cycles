import Flammenkamp.Connectivity

namespace Flammenkamp.Connectivity

-- For the eight dependent cases the common ratio is 2. A translated
-- generator consumes the listed cells at shift 0 or at shift i.
def halfMove (j u v shift : Nat) : Table :=
  (List.range j).map fun k => (u*2^k, v*2^(j-1-(k+shift)%j))

def stuck (B i j : Nat) (L : Table) : Prop :=
  ∀ u v : Nat, u*2^(j-1) ≤ 21 → v*2^(j-1) ≤ 21 → u*v*2^(j-1) = B →
    (¬ ∀ z ∈ halfMove j u v 0, z ∈ L) ∧ (¬ ∀ z ∈ halfMove j u v i, z ∈ L)

def test (B i j : Nat) (L : Table) : Bool :=
  (List.range 6).all fun u => (List.range 6).all fun v =>
    if u*v*2^(j-1)=B then
      !(halfMove j u v 0).all (fun z => L.contains z) &&
      !(halfMove j u v i).all (fun z => L.contains z)
    else true

theorem test_stuck {B i j : Nat} {L : Table}
    (hj : 4 ≤ 2^(j-1)) (h : test B i j L = true) : stuck B i j L := by
  intro u v hu hv hb
  have bound (z : Nat) (hz : z*2^(j-1) ≤ 21) : z < 6 := by
    have := Nat.mul_le_mul_left z hj
    omega
  simp only [test,List.all_eq_true,List.mem_range] at h
  have h' := h u (bound u hu) v (bound v hv)
  rw [ite_eq_left hb, Bool.and_eq_true] at h'
  constructor
  · intro l
    have k : (halfMove j u v 0).all (fun z => L.contains z) = true := by
      simpa only [List.all_eq_true,List.contains_iff_mem] using l
    rw [k] at h'
    cases h'.1
  · intro l
    have k : (halfMove j u v i).all (fun z => L.contains z) = true := by
      simpa only [List.all_eq_true,List.contains_iff_mem] using l
    rw [k] at h'
    cases h'.2

def obstruction (A B C i j : Nat) (X Y R S : Table) : Prop :=
  B = A*2^i ∧ C = A*2^j ∧ i < j ∧ i > 0 ∧ Nat.gcd i j = 1 ∧
  pair22 [A,B,C] X Y R S ∧ stuck B i j X ∧ stuck B i j Y

set_option maxHeartbeats 1600000
set_option maxRecDepth 8192

def common1 : Table := [(1,2),(1,2),(1,2),(1,2),(1,2),(1,2),(1,2),(1,2)]
def left1 : Table := [(1,8),(2,1),(8,2)] ++ common1
def right1 : Table := [(1,2),(2,8),(8,1)] ++ common1
def rows1 : Table := [(0,8),(1,2),(3,4),(5,6),(7,9),(10,11),(12,13),(14,15),(16,17),(18,19),(20,21)]
def cols1 : Table := [(0,8),(1,3),(2,4),(5,6),(7,9),(10,12),(11,13),(14,16),(15,17),(18,20),(19,21)]

theorem dependent1 : obstruction 2 8 16 2 3 left1 right1 rows1 cols1 := by
  refine ⟨by decide,by decide,by decide,by decide,by decide,?_,
    test_stuck (by decide) (by decide +kernel),test_stuck (by decide) (by decide +kernel)⟩
  refine ⟨valid_proper (by decide +kernel),valid_proper (by decide +kernel),rfl,rfl,
    perm (by decide +kernel),perm (by decide +kernel),perm (by decide +kernel),perm (by decide +kernel),
    perm (by decide +kernel),support (by decide +kernel) (by decide +kernel),?_⟩
  intro p
  exact (show (1,8) ∉ right1 by decide +kernel) (p.mem_iff.mp (by decide +kernel))
#print axioms dependent1

def common2 : Table := [(1,2),(1,2),(1,2),(1,2),(1,2),(1,2),(1,2),(1,2)]
def left2 : Table := [(1,16),(2,1),(16,2)] ++ common2
def right2 : Table := [(1,2),(2,16),(16,1)] ++ common2
def rows2 : Table := [(0,16),(1,2),(3,4),(5,6),(7,8),(9,10),(11,12),(13,14),(15,17),(18,19),(20,21)]
def cols2 : Table := [(0,16),(1,3),(2,4),(5,7),(6,8),(9,11),(10,12),(13,14),(15,17),(18,20),(19,21)]

theorem dependent2 : obstruction 2 16 32 3 4 left2 right2 rows2 cols2 := by
  refine ⟨by decide,by decide,by decide,by decide,by decide,?_,
    test_stuck (by decide) (by decide +kernel),test_stuck (by decide) (by decide +kernel)⟩
  refine ⟨valid_proper (by decide +kernel),valid_proper (by decide +kernel),rfl,rfl,
    perm (by decide +kernel),perm (by decide +kernel),perm (by decide +kernel),perm (by decide +kernel),
    perm (by decide +kernel),support (by decide +kernel) (by decide +kernel),?_⟩
  intro p
  exact (show (1,16) ∉ right2 by decide +kernel) (p.mem_iff.mp (by decide +kernel))
#print axioms dependent2

def common3 : Table := [(1,4),(1,4),(1,4),(1,4),(1,4),(1,4),(1,4),(1,8)]
def left3 : Table := [(1,8),(4,1),(8,4)] ++ common3
def right3 : Table := [(1,4),(4,8),(8,1)] ++ common3
def rows3 : Table := [(0,8),(1,2),(3,4),(5,9),(6,7),(10,11),(12,13),(14,15),(16,17),(18,19),(20,21)]
def cols3 : Table := [(0,8),(1,5),(2,6),(3,7),(4,12),(9,13),(10,14),(11,15),(16,20),(17,21),(18,19)]

theorem dependent3 : obstruction 4 8 32 1 3 left3 right3 rows3 cols3 := by
  refine ⟨by decide,by decide,by decide,by decide,by decide,?_,
    test_stuck (by decide) (by decide +kernel),test_stuck (by decide) (by decide +kernel)⟩
  refine ⟨valid_proper (by decide +kernel),valid_proper (by decide +kernel),rfl,rfl,
    perm (by decide +kernel),perm (by decide +kernel),perm (by decide +kernel),perm (by decide +kernel),
    perm (by decide +kernel),support (by decide +kernel) (by decide +kernel),?_⟩
  intro p
  exact (show (4,1) ∉ right3 by decide +kernel) (p.mem_iff.mp (by decide +kernel))
#print axioms dependent3

def common4 : Table := [(2,2),(2,2),(2,2),(2,2),(2,2),(2,2),(2,2),(4,1)]
def left4 : Table := [(1,16),(2,2),(8,4)] ++ common4
def right4 : Table := [(1,4),(2,16),(8,2)] ++ common4
def rows4 : Table := [(0,8),(1,5),(2,3),(4,6),(7,9),(10,12),(11,13),(14,16),(15,17),(18,20),(19,21)]
def cols4 : Table := [(0,16),(1,5),(2,3),(4,6),(7,9),(8,10),(11,13),(12,14),(15,17),(18,20),(19,21)]

theorem dependent4 : obstruction 4 16 32 2 3 left4 right4 rows4 cols4 := by
  refine ⟨by decide,by decide,by decide,by decide,by decide,?_,
    test_stuck (by decide) (by decide +kernel),test_stuck (by decide) (by decide +kernel)⟩
  refine ⟨valid_proper (by decide +kernel),valid_proper (by decide +kernel),rfl,rfl,
    perm (by decide +kernel),perm (by decide +kernel),perm (by decide +kernel),perm (by decide +kernel),
    perm (by decide +kernel),support (by decide +kernel) (by decide +kernel),?_⟩
  intro p
  exact (show (1,16) ∉ right4 by decide +kernel) (p.mem_iff.mp (by decide +kernel))
#print axioms dependent4

def common5 : Table := [(4,2),(4,2),(4,2),(4,2),(4,2),(4,2),(4,2),(8,1)]
def left5 : Table := [(1,16),(4,2),(8,8)] ++ common5
def right5 : Table := [(1,8),(4,16),(8,2)] ++ common5
def rows5 : Table := [(0,8),(1,5),(2,6),(3,7),(4,12),(9,13),(10,14),(11,15),(16,20),(17,21),(18,19)]
def cols5 : Table := [(0,16),(1,9),(2,4),(3,5),(6,7),(8,10),(11,13),(12,14),(15,17),(18,20),(19,21)]

theorem dependent5 : obstruction 8 16 64 1 3 left5 right5 rows5 cols5 := by
  refine ⟨by decide,by decide,by decide,by decide,by decide,?_,
    test_stuck (by decide) (by decide +kernel),test_stuck (by decide) (by decide +kernel)⟩
  refine ⟨valid_proper (by decide +kernel),valid_proper (by decide +kernel),rfl,rfl,
    perm (by decide +kernel),perm (by decide +kernel),perm (by decide +kernel),perm (by decide +kernel),
    perm (by decide +kernel),support (by decide +kernel) (by decide +kernel),?_⟩
  intro p
  exact (show (1,16) ∉ right5 by decide +kernel) (p.mem_iff.mp (by decide +kernel))
#print axioms dependent5

def common6 : Table := [(2,4),(2,4),(2,4),(2,4),(2,4),(2,4),(2,4),(2,4)]
def left6 : Table := [(1,16),(8,1),(16,8)] ++ common6
def right6 : Table := [(1,8),(8,16),(16,1)] ++ common6
def rows6 : Table := [(0,16),(1,9),(2,4),(3,5),(6,7),(8,10),(11,13),(12,14),(15,17),(18,20),(19,21)]
def cols6 : Table := [(0,16),(1,5),(2,6),(3,7),(4,8),(9,13),(10,14),(11,15),(12,20),(17,21),(18,19)]

theorem dependent6 : obstruction 8 16 128 1 4 left6 right6 rows6 cols6 := by
  refine ⟨by decide,by decide,by decide,by decide,by decide,?_,
    test_stuck (by decide) (by decide +kernel),test_stuck (by decide) (by decide +kernel)⟩
  refine ⟨valid_proper (by decide +kernel),valid_proper (by decide +kernel),rfl,rfl,
    perm (by decide +kernel),perm (by decide +kernel),perm (by decide +kernel),perm (by decide +kernel),
    perm (by decide +kernel),support (by decide +kernel) (by decide +kernel),?_⟩
  intro p
  exact (show (1,16) ∉ right6 by decide +kernel) (p.mem_iff.mp (by decide +kernel))
#print axioms dependent6

def common7 : Table := [(2,4),(2,4),(2,4),(2,4),(2,4),(2,4),(1,8),(8,1)]
def left7 : Table := [(2,16),(4,2),(16,4)] ++ common7
def right7 : Table := [(2,4),(4,16),(16,2)] ++ common7
def rows7 : Table := [(0,16),(1,9),(2,6),(3,4),(5,7),(8,10),(11,13),(12,14),(15,17),(18,20),(19,21)]
def cols7 : Table := [(0,16),(1,5),(2,10),(3,7),(4,6),(8,12),(9,13),(11,15),(14,18),(17,21),(19,20)]

theorem dependent7 : obstruction 8 32 64 2 3 left7 right7 rows7 cols7 := by
  refine ⟨by decide,by decide,by decide,by decide,by decide,?_,
    test_stuck (by decide) (by decide +kernel),test_stuck (by decide) (by decide +kernel)⟩
  refine ⟨valid_proper (by decide +kernel),valid_proper (by decide +kernel),rfl,rfl,
    perm (by decide +kernel),perm (by decide +kernel),perm (by decide +kernel),perm (by decide +kernel),
    perm (by decide +kernel),support (by decide +kernel) (by decide +kernel),?_⟩
  intro p
  exact (show (2,16) ∉ right7 by decide +kernel) (p.mem_iff.mp (by decide +kernel))
#print axioms dependent7

def common8 : Table := [(2,8),(2,8),(2,8),(2,8),(2,8),(8,2),(1,16),(16,1)]
def left8 : Table := [(2,16),(8,2),(16,8)] ++ common8
def right8 : Table := [(2,8),(8,16),(16,2)] ++ common8
def rows8 : Table := [(0,16),(1,17),(2,10),(3,11),(4,6),(5,7),(8,9),(12,14),(13,15),(18,20),(19,21)]
def cols8 : Table := [(0,16),(1,17),(2,10),(3,11),(4,12),(5,13),(6,14),(7,15),(8,9),(18,20),(19,21)]

theorem dependent8 : obstruction 16 32 128 1 3 left8 right8 rows8 cols8 := by
  refine ⟨by decide,by decide,by decide,by decide,by decide,?_,
    test_stuck (by decide) (by decide +kernel),test_stuck (by decide) (by decide +kernel)⟩
  refine ⟨valid_proper (by decide +kernel),valid_proper (by decide +kernel),rfl,rfl,
    perm (by decide +kernel),perm (by decide +kernel),perm (by decide +kernel),perm (by decide +kernel),
    perm (by decide +kernel),support (by decide +kernel) (by decide +kernel),?_⟩
  intro p
  exact (show (2,16) ∉ right8 by decide +kernel) (p.mem_iff.mp (by decide +kernel))
#print axioms dependent8
end Flammenkamp.Connectivity

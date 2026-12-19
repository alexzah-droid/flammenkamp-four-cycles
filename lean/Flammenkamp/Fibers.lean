import Flammenkamp.Connectivity
namespace Flammenkamp.Fibers
open Flammenkamp.Connectivity

def size (x y d : Nat) : Nat := (x+1)*(y+1)-d*(d+1)/2

-- The two widths are ordered x ≥ y. A common cell may impose a
-- lower bound d on the sum of the two integer parameters.
theorem bounds (x y d : Nat) (ord : y ≤ x) (small : d ≤ y)
    (budget : 3*(x+y) ≤ 11+d) :
    size x y d ≤ 8 ∧
    (size x y d = 8 ↔ x=2 ∧ y=2 ∧ d=1) ∧
    (d=0 → size x y d ≤ 6 ∧ (size x y d = 6 ↔ x=2 ∧ y=1)) := by
  rcases (show d=0 ∨ d=1 ∨ d=2 by omega) with rfl|rfl|rfl
  · rcases (show y=0 ∨ y=1 by omega) with rfl|rfl
    · simp [size]; omega
    · rcases (show x=1 ∨ x=2 by omega) with rfl|rfl <;> decide
  · rcases (show y=1 ∨ y=2 by omega) with rfl|rfl
    · rcases (show x=1 ∨ x=2 ∨ x=3 by omega) with rfl|rfl|rfl <;> decide
    · rw [show x=2 by omega]; decide
  · rw [show x=2 by omega,show y=2 by omega]; decide

def key (a b : Cell) (L : Table) := (L.count a,L.count b)
theorem different {a b : Cell} {F : List Table} (h : (F.map (key a b)).Nodup) :
    F.Pairwise (fun X Y => ¬ X.Perm Y) := by
  induction F with
  | nil => exact List.Pairwise.nil
  | cons X F ih =>
    rw [List.map_cons,List.nodup_cons] at h
    refine List.pairwise_cons.mpr ⟨?_,ih h.2⟩
    intro Y hy p
    have eq : key a b Y = key a b X :=
      Prod.ext (p.symm.count_eq a) (p.symm.count_eq b)
    exact h.1 (List.mem_map.mpr ⟨Y,hy,eq⟩)

def family (k : Nat) (totals : List Nat) (R C : Table) (F : List Table) : Prop :=
  proper R ∧ proper C ∧ F.length=k ∧ F.Pairwise (fun X Y => ¬X.Perm Y) ∧
  ∀ X ∈ F, X.length=11 ∧ (X.map Prod.fst).Perm (gaps R) ∧
    (X.map Prod.snd).Perm (gaps C) ∧ (X.map product).Perm totals

def matchesMargins (totals : List Nat) (R C X : Table) : Bool :=
  (X.length==11) && same (X.map Prod.fst) (gaps R) &&
  same (X.map Prod.snd) (gaps C) && same (X.map product) totals

theorem certify {k : Nat} {totals : List Nat} {R C : Table} {F : List Table} (a b : Cell)
    (r : valid R=true) (c : valid C=true) (n : F.length=k)
    (unique : (F.map (key a b)).Nodup) (ok : F.all (matchesMargins totals R C)=true) :
    family k totals R C F := by
  refine ⟨valid_proper r,valid_proper c,n,different unique,?_⟩
  intro X hx
  have t := List.all_eq_true.mp ok X hx
  simp only [matchesMargins,Bool.and_eq_true,beq_iff_eq] at t
  exact ⟨t.1.1.1,perm t.1.1.2,perm t.1.2,perm t.2⟩

set_option maxHeartbeats 3000000
set_option maxRecDepth 8192
-- Witnesses for disjoint and intersecting moves.

def rows6 : Table := [(0,8),(1,7),(2,6),(3,4),(5,9),(10,13),(11,12),(14,17),(15,16),(18,20),(19,21)]
def cols6 : Table := [(0,8),(1,9),(2,6),(3,5),(4,10),(7,13),(11,17),(12,15),(14,16),(18,21),(19,20)]
def tables6 : List Table := [
  [(1,6),(1,8),(1,8),(2,3),(2,4),(3,2),(3,2),(4,6),(4,6),(6,1),(8,3)],
  [(1,6),(1,8),(1,8),(2,3),(2,3),(3,2),(3,2),(4,6),(4,6),(6,4),(8,1)],
  [(1,6),(1,6),(1,8),(2,3),(2,4),(3,2),(3,8),(4,2),(4,6),(6,1),(8,3)],
  [(1,6),(1,6),(1,8),(2,3),(2,3),(3,2),(3,8),(4,2),(4,6),(6,4),(8,1)],
  [(1,6),(1,6),(1,6),(2,3),(2,4),(3,8),(3,8),(4,2),(4,2),(6,1),(8,3)],
  [(1,6),(1,6),(1,6),(2,3),(2,3),(3,8),(3,8),(4,2),(4,2),(6,4),(8,1)]]

theorem witness6 : family 6 [6,6,6,6,6,8,8,8,24,24,24] rows6 cols6 tables6 := by
  exact certify (R:=rows6) (C:=cols6) (F:=tables6) (3, 2) (6, 1) (by decide +kernel) (by decide +kernel) rfl
    (by decide +kernel) (by decide +kernel)
#print axioms witness6

def rows8 : Table := [(0,9),(1,10),(2,8),(3,6),(4,7),(5,11),(12,15),(13,14),(16,18),(17,19),(20,21)]
def cols8 : Table := [(0,9),(1,10),(2,8),(3,6),(4,7),(5,11),(12,15),(13,14),(16,18),(17,19),(20,21)]
def tables8 : List Table := [
  [(1,9),(1,9),(2,3),(2,3),(3,2),(3,6),(3,6),(6,1),(6,3),(9,1),(9,2)],
  [(1,9),(1,9),(2,3),(2,3),(3,3),(3,6),(3,6),(6,1),(6,1),(9,2),(9,2)],
  [(1,6),(1,9),(2,3),(2,9),(3,2),(3,2),(3,6),(6,3),(6,3),(9,1),(9,1)],
  [(1,6),(1,9),(2,3),(2,9),(3,2),(3,3),(3,6),(6,1),(6,3),(9,1),(9,2)],
  [(1,6),(1,9),(2,3),(2,9),(3,3),(3,3),(3,6),(6,1),(6,1),(9,2),(9,2)],
  [(1,6),(1,6),(2,9),(2,9),(3,2),(3,2),(3,3),(6,3),(6,3),(9,1),(9,1)],
  [(1,6),(1,6),(2,9),(2,9),(3,2),(3,3),(3,3),(6,1),(6,3),(9,1),(9,2)],
  [(1,6),(1,6),(2,9),(2,9),(3,3),(3,3),(3,3),(6,1),(6,1),(9,2),(9,2)]]

theorem witness8 : family 8 [6,6,6,6,9,9,9,18,18,18,18] rows8 cols8 tables8 := by
  exact certify (R:=rows8) (C:=cols8) (F:=tables8) (3, 6) (9, 1) (by decide +kernel) (by decide +kernel) rfl
    (by decide +kernel) (by decide +kernel)
#print axioms witness8

#print axioms bounds
end Flammenkamp.Fibers

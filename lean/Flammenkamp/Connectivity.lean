import Std
namespace Flammenkamp.Connectivity

abbrev Cell := Nat × Nat
abbrev Table := List Cell
def gaps (L : Table) := L.map fun p => p.2 - p.1
def endpoints (L : Table) := L.flatMap fun p => [p.1,p.2]
def product (p : Cell) := p.1 * p.2
def proper (L : Table) : Prop :=
  (endpoints L).Perm (List.range 22) ∧ ∀ p ∈ L, p.1 < p.2

-- One oriented three-cycle. Ordering the three input cells differently
-- includes the opposite orientation. Only distinct rows and columns matter.
def exchange (T : List Nat) (a b c : Cell) : Prop :=
  a.1 ≠ b.1 ∧ a.1 ≠ c.1 ∧ b.1 ≠ c.1 ∧
  a.2 ≠ b.2 ∧ a.2 ≠ c.2 ∧ b.2 ≠ c.2 ∧
  a.1*b.2 ∈ T ∧ b.1*c.2 ∈ T ∧ c.1*a.2 ∈ T

def isolated (T : List Nat) (X : Table) : Prop :=
  ∀ a ∈ X, ∀ b ∈ X, ∀ c ∈ X, ¬exchange T a b c

def pair22 (T : List Nat) (X Y R C : Table) : Prop :=
  proper R ∧ proper C ∧ X.length=11 ∧ Y.length=11 ∧
  (X.map Prod.fst).Perm (gaps R) ∧ (X.map Prod.snd).Perm (gaps C) ∧
  (Y.map Prod.fst).Perm (gaps R) ∧ (Y.map Prod.snd).Perm (gaps C) ∧
  (X.map product).Perm (Y.map product) ∧
  (∀ a, a ∈ X.map product ↔ a ∈ T) ∧
  ¬X.Perm Y

def example22 (T : List Nat) (X Y R C : Table) : Prop :=
  pair22 T X Y R C ∧ isolated T X ∧ isolated T Y

def ins (x : Nat) : List Nat → List Nat
  | [] => [x]
  | y::ys => if x ≤ y then x::y::ys else y :: ins x ys
def ordered : List Nat → List Nat
  | [] => []
  | x :: xs => ins x (ordered xs)

theorem ins_perm (x : Nat) (L : List Nat) : (ins x L).Perm (x::L) := by
  induction L with
  | nil => exact List.Perm.refl _
  | cons y ys ih =>
    rw [ins]
    split
    · exact List.Perm.refl _
    · exact (List.Perm.cons y ih).trans (List.Perm.swap _ _ _)

theorem sort_perm (L : List Nat) : (ordered L).Perm L := by
  induction L with
  | nil => exact List.Perm.refl _
  | cons x xs ih => exact (ins_perm x (ordered xs)).trans (List.Perm.cons x ih)

def same (L M : List Nat) : Bool := ordered L == ordered M
theorem perm {L M : List Nat} (h : same L M = true) : L.Perm M := by
  unfold same at h
  have eq := eq_of_beq h
  have p := sort_perm L
  rw [eq] at p
  exact p.symm.trans (sort_perm M)

def valid (L : Table) :=
  same (endpoints L) (List.range 22) && L.all (fun p => decide (p.1 < p.2))
theorem valid_proper {L : Table} (h : valid L = true) : proper L := by
  simp only [valid,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at h
  exact ⟨perm h.1,h.2⟩

def blocked (T : List Nat) (L : Table) : Bool :=
  L.all fun a => L.all fun b => L.all fun c =>
    decide (¬(a.1 ≠ b.1 ∧ a.1 ≠ c.1 ∧ b.1 ≠ c.1 ∧
      a.2 ≠ b.2 ∧ a.2 ≠ c.2 ∧ b.2 ≠ c.2 ∧
      a.1*b.2 ∈ T ∧ b.1*c.2 ∈ T ∧ c.1*a.2 ∈ T))
theorem blocked_isolated {T : List Nat} {L : Table} (h : blocked T L = true) :
    isolated T L := by
  simpa only [blocked, List.all_eq_true, decide_eq_true_eq, isolated, exchange] using h

-- To keep reduction small, check the obstruction on the support alone.
theorem restrict {T : List Nat} {L S : Table} (h : L.all (fun p => S.contains p) = true)
    (k : blocked T S = true) : isolated T L := by
  simp only [List.all_eq_true,List.contains_iff_mem] at h
  intro a ha b hb c hc
  exact blocked_isolated k a (h a ha) b (h b hb) c (h c hc)

theorem support {T U : List Nat}
    (h : U.all (fun p => T.contains p) = true)
    (k : T.all (fun p => U.contains p) = true) :
    ∀ a, a ∈ U ↔ a ∈ T := by
  simp only [List.all_eq_true,List.contains_iff_mem] at h k
  exact fun a => ⟨h a,k a⟩

def X₁ : Table := [(1,12),(3,4),(9,2),(6,3),(4,9),(2,18)] ++
  List.replicate 4 (3,4) ++ [(4,3)]
def Y₁ : Table := [(3,12),(9,4),(6,2),(4,3),(2,9),(1,18)] ++
  List.replicate 4 (3,4) ++ [(4,3)]
def R₁ : Table := [(0,9),(1,7),(2,6),(3,4),(5,8),(10,14),(11,13),(12,15),(16,19),(17,20),(18,21)]
def C₁ : Table := [(0,18),(1,13),(2,11),(3,7),(4,8),(5,9),(6,10),(12,15),(14,17),(16,20),(19,21)]
def X₂ : Table := [(2,12),(3,8),(9,4),(18,2),(12,6),(4,18)] ++
  List.replicate 3 (4,6) ++ [(3,8),(8,3)]
def Y₂ : Table := [(3,12),(9,8),(18,4),(12,2),(4,6),(2,18)] ++
  List.replicate 3 (4,6) ++ [(3,8),(8,3)]
def R₂ : Table := [(0,18),(1,13),(2,11),(3,6),(4,12),(5,8),(7,9),(10,14),(15,19),(16,20),(17,21)]
def C₂ : Table := [(0,18),(1,13),(2,8),(3,9),(4,12),(5,11),(6,14),(7,10),(15,21),(16,20),(17,19)]

set_option maxHeartbeats 1600000
set_option maxRecDepth 8192
theorem first : example22 [12,18,36] X₁ Y₁ R₁ C₁ := by
  refine ⟨⟨valid_proper (by decide +kernel),valid_proper (by decide +kernel),rfl,rfl,
    perm (by decide +kernel),perm (by decide +kernel),perm (by decide +kernel),perm (by decide +kernel),
    perm (by decide +kernel),support (by decide +kernel) (by decide +kernel),?_⟩,?_,?_⟩
  · intro p
    exact (show (1,12) ∉ Y₁ by decide +kernel) (p.mem_iff.mp (by decide +kernel))
  · exact restrict (S := [(1,12),(3,4),(9,2),(6,3),(4,9),(2,18),(4,3)]) (by decide +kernel) (by decide +kernel)
  · exact restrict (S := [(3,12),(9,4),(6,2),(4,3),(2,9),(1,18),(3,4)]) (by decide +kernel) (by decide +kernel)

theorem second : example22 [24,36,72] X₂ Y₂ R₂ C₂ := by
  refine ⟨⟨valid_proper (by decide +kernel),valid_proper (by decide +kernel),rfl,rfl,
    perm (by decide +kernel),perm (by decide +kernel),perm (by decide +kernel),perm (by decide +kernel),
    perm (by decide +kernel),support (by decide +kernel) (by decide +kernel),?_⟩,?_,?_⟩
  · intro p
    exact (show (2,12) ∉ Y₂ by decide +kernel) (p.mem_iff.mp (by decide +kernel))
  · exact restrict (S := [(2,12),(3,8),(9,4),(18,2),(12,6),(4,18),(4,6),(8,3)]) (by decide +kernel) (by decide +kernel)
  · exact restrict (S := [(3,12),(9,8),(18,4),(12,2),(4,6),(2,18),(3,8),(8,3)]) (by decide +kernel) (by decide +kernel)

#print axioms first
#print axioms second
end Flammenkamp.Connectivity

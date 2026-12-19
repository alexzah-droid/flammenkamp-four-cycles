import Flammenkamp.Geometry
namespace Flammenkamp

-- Four translates of an m by m permutation pattern.
def Half (P : Pt → Prop) (m : Nat) (f : Nat → Nat) : Prop :=
  (List.map f (List.range m)).Perm (List.range m) ∧
  ∀ i, i < m → P (i,f i) ∧ P (i+m,f i) ∧ P (i,f i+m) ∧ P (i+m,f i+m)

private theorem anti (p q r : Pt) (h : p.1 + p.2 = q.1 + q.2)
    (g : p.1 + p.2 = r.1 + r.2) : area p q r = 0 := by
  have a : (q.2 : Int) - p.2 = -((q.1 : Int) - p.1) := by omega
  have b : (r.2 : Int) - p.2 = -((r.1 : Int) - p.1) := by omega
  unfold area
  rw [a,b,Int.mul_neg,Int.mul_neg,Int.mul_comm]
  omega

private theorem clash {P : Pt → Prop} {m i j : Nat} {f : Nat → Nat}
    (ht : NoThree P) (h : Half P m f) (hi : i < m) (hj : j < m) (ne : i ≠ j)
    (eq : i + f i = j + f j ∨ i + f i + m = j + f j) : False := by
  obtain ⟨_,u,v,_⟩ := h.2 i hi
  obtain ⟨w,z,_,_⟩ := h.2 j hj
  rcases eq with e | e
  · apply ht _ _ _ u v z <;> first | (intro k; simp at k; omega) | (apply anti <;> simp <;> omega)
  · apply ht _ _ _ u v w <;> first | (intro k; simp at k; omega) | (apply anti <;> simp <;> omega)

private theorem bound {P : Pt → Prop} {m i : Nat} {f : Nat → Nat}
    (h : Half P m f) (hi : i < m) : f i < m :=
  List.mem_range.mp (h.1.mem_iff.mp (List.mem_map.mpr ⟨i,List.mem_range.mpr hi,rfl⟩))

theorem diagonal_perm {P : Pt → Prop} {m : Nat} {f : Nat → Nat}
    (ht : NoThree P) (h : Half P m f) :
    ((List.range m).map fun i => (i + f i) % m).Perm (List.range m) := by
  let xs := (List.range m).map fun i => (i + f i) % m
  have sub : xs ⊆ List.range m := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx
    exact List.mem_range.mpr (Nat.mod_lt _ (Nat.zero_lt_of_lt (List.mem_range.mp hi)))
  have nd : xs.Nodup := by
    unfold xs List.Nodup
    rw [List.pairwise_map, List.pairwise_iff_getElem]
    intro i j hi hj lt
    rw [List.getElem_range, List.getElem_range]
    simp only [List.length_range] at hi hj
    intro eq
    have reduce (k : Nat) (hk : k < m) :
        (k + f k) % m = k + f k ∨ (k + f k) % m + m = k + f k := by
      have := bound h hk
      by_cases small : k + f k < m
      · exact Or.inl (Nat.mod_eq_of_lt small)
      · right
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        omega
    have a := reduce i hi
    have b := reduce j hj
    by_cases c : i + f i ≤ j + f j
    · exact clash ht h hi hj (by omega) (by omega)
    · exact clash ht h hj hi (by omega) (by omega)
  apply (List.perm_ext_iff_of_nodup nd List.nodup_range).mpr
  intro x
  refine ⟨fun hx => sub hx, fun hx => ?_⟩
  apply Classical.byContradiction
  intro miss
  have nd' : (x::xs).Nodup := List.nodup_cons.mpr ⟨miss,nd⟩
  have more := nd'.length_le_of_subset (l₂ := List.range m) (by
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · exact hx
    · exact sub hy)
  simp [xs] at more

  omega

private theorem eq_sum {xs ys : List Nat} (h : xs.Perm ys) : xs.sum = ys.sum := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]
  | swap => simp [Nat.add_left_comm]
  | trans _ _ h1 h2 => exact h1.trans h2

private theorem mod_sum (xs : List Nat) (m : Nat) (f : Nat → Nat) :
    ((xs.map fun i => (i + f i) % m).sum) % m =
    (xs.sum + (xs.map f).sum) % m := by
  induction xs with
  | nil => simp
  | cons i l ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [Nat.mod_add_mod, ← Nat.add_mod_mod, ih, Nat.add_mod_mod]
    congr 1
    omega

private theorem triangle (k : Nat) :
    (List.range (2*(k+1))).sum = 2*(k+1)*k + (k+1) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [show 2*(k+1+1) = 2*(k+1)+1+1 by omega, List.range_succ, List.range_succ,
        List.sum_append, List.sum_append, ih]
    simp only [List.sum_cons,List.sum_nil,Nat.add_zero]
    grind

-- n=4(k+1), with both coordinates paired at separation n/2.
theorem no_half_even {P : Pt → Prop} (ht : NoThree P) (k : Nat) (f : Nat → Nat) :
    ¬ Half P (2*(k+1)) f := by
  intro h
  have eq := mod_sum (List.range (2*(k+1))) (2*(k+1)) f
  rw [eq_sum (diagonal_perm ht h),eq_sum h.1,triangle] at eq
  have rearrange : 2*(k+1)*k+(k+1)+(2*(k+1)*k+(k+1)) = 2*(k+1)*(2*k+1)+0 := by
    grind
  rw [rearrange,Nat.mul_add_mod,Nat.mul_add_mod,Nat.mod_eq_of_lt (by omega),
    Nat.mod_eq_of_lt (by omega)] at eq
  omega

#print axioms no_half_even
end Flammenkamp

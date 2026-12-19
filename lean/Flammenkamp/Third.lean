import Flammenkamp.Half

namespace Flammenkamp

private def flipY (m : Nat) (p : Pt) : Pt := (p.1, 2*m-1-p.2)
private def reflected (m : Nat) (P : Pt → Prop) (p : Pt) : Prop :=
  p.2 < 2*m ∧ P (flipY m p)

private theorem reflect_clear {m : Nat} {P : Pt → Prop} (ht : NoThree P) :
    NoThree (reflected m P) := by
  intro p q r hp hq hr pq pr qr hzero
  obtain ⟨bp,pp⟩ := hp
  obtain ⟨bq,qq⟩ := hq
  obtain ⟨br,rr⟩ := hr
  have inj (a b : Pt) (ha : a.2 < 2*m) (hb : b.2 < 2*m)
      (hne : a ≠ b) : flipY m a ≠ flipY m b := by
    intro he
    simp [flipY] at he
    exact hne (Prod.ext he.1 (by omega))
  apply ht _ _ _ pp qq rr (inj _ _ bp bq pq) (inj _ _ bp br pr) (inj _ _ bq br qr)
  have diff (a : Pt) (ha : a.2 < 2*m) :
      ((flipY m a).2 : Int) - (flipY m p).2 = -((a.2 : Int)-p.2) := by
    unfold flipY
    simp only
    omega
  unfold area
  rw [diff q bq, diff r br,Int.mul_neg,Int.mul_neg]
  simp only [flipY]
  unfold area at hzero
  omega

private theorem reflect_half {m : Nat} {P : Pt → Prop} {f : Nat → Nat}
    (h : Half P m f) : Half (reflected m P) m (fun i => m-1-f i) := by
  constructor
  · have rev : (List.range m).map (fun i => m-1-i) = (List.range m).reverse := by
      apply List.ext_getElem (by simp)
      intro i hi hj
      rw [List.getElem_map, List.getElem_range, List.getElem_reverse, List.getElem_range]
      simp
    have perm := h.1.map (fun i => m-1-i)
    rw [rev,List.map_map] at perm
    exact perm.trans (List.reverse_perm _)
  · intro i hi
    have b : f i < m :=
      List.mem_range.mp (h.1.mem_iff.mp (List.mem_map.mpr ⟨i,List.mem_range.mpr hi,rfl⟩))
    obtain ⟨a,c,d,e⟩ := h.2 i hi
    simp only [reflected,flipY]
    rw [show 2*m-1-(m-1-f i) = f i+m by omega,
        show 2*m-1-(m-1-f i+m) = f i by omega]
    exact ⟨⟨by omega,d⟩,⟨by omega,e⟩,⟨by omega,a⟩,⟨by omega,c⟩⟩

private def S (xs : List Nat) (f : Nat → Nat) := (xs.map f).sum

private theorem perm_sum {xs ys : List Nat} (h : xs.Perm ys) (f : Nat → Nat) :
    S xs f = S ys f := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [S] at ih ⊢; exact ih
  | swap => simp [S,Nat.add_left_comm]
  | trans _ _ h1 h2 => exact h1.trans h2

private theorem sq_pair (xs : List Nat) (m : Nat) (f : Nat → Nat)
    (bounds : ∀ i ∈ xs, f i < m) :
    S xs (fun i => (i+f i)^2) + S xs (fun i => (i+(m-1-f i))^2) +
      2*(m-1)*S xs f =
    2*S xs (fun i => i^2) + 2*S xs (fun i => (f i)^2) +
      xs.length*(m-1)^2 + 2*(m-1)*xs.sum := by
  induction xs with
  | nil => simp [S]
  | cons i l ih =>
    have eq := ih (fun j hj => bounds j (List.mem_cons_of_mem _ hj))
    have step : m-1-f i+f i = m-1 := Nat.sub_add_cancel (by
      have := bounds i (by simp)
      omega)
    simp only [S,List.map_cons,List.sum_cons,List.length_cons] at eq ⊢
    grind

private theorem split_mod (xs : List Nat) (m : Nat) (f : Nat → Nat) :
    ∃ k, S xs (fun i => (i+f i)^2) =
      S xs (fun i => ((i+f i)%m)^2) + m*k := by
  induction xs with
  | nil => exact ⟨0,by simp [S]⟩
  | cons i l ih =>
    obtain ⟨k,eq⟩ := ih
    let a := i+f i
    refine ⟨k+a/m*(a+a%m),?_⟩
    have e : a%m+m*(a/m)=a := Nat.mod_add_div a m
    simp only [S,List.map_cons,List.sum_cons] at eq ⊢
    grind

private theorem residue (m : Nat) {f : Nat → Nat}
    (p : ((List.range m).map fun i => (i+f i)%m).Perm (List.range m)) :
    ∃ k, S (List.range m) (fun i => (i+f i)^2) =
      S (List.range m) (fun i => i^2) + m*k := by
  obtain ⟨k,eq⟩ := split_mod (List.range m) m f
  have ep := perm_sum p (fun i => i^2)
  simp only [S,List.map_map,Function.comp_def] at ep eq ⊢
  exact ⟨k,by rw [eq,ep]⟩

private theorem twice_dvd {m : Nat} {P : Pt → Prop} {f : Nat → Nat}
    (ht : NoThree P) (h : Half P m f) :
    m ∣ 2*S (List.range m) (fun i => i^2) := by
  have b (i : Nat) (hi : i ∈ List.range m) : f i < m :=
    List.mem_range.mp (h.1.mem_iff.mp (List.mem_map.mpr ⟨i,hi,rfl⟩))
  have eq := sq_pair (List.range m) m f b
  obtain ⟨u,eu⟩ := residue m (diagonal_perm ht h)
  obtain ⟨v,ev⟩ := residue m (diagonal_perm (reflect_clear ht) (reflect_half h))
  have e1 : S (List.range m) f = (List.range m).sum := by
    simpa [S,Function.comp_def] using perm_sum h.1 id
  have e2 : S (List.range m) (fun i => (f i)^2) = S (List.range m) (fun i => i^2) := by
    simpa [S,Function.comp_def] using perm_sum h.1 (fun i => i^2)
  rw [eu,ev,e1,e2,List.length_range] at eq
  apply (Nat.dvd_add_iff_left (Nat.dvd_mul_right m ((m-1)^2))).mpr
  exact ⟨u+v,by grind⟩

private theorem square_sum (t : Nat) :
    2*S (List.range (3*t)) (fun i => i^2) + 9*t^2 = 18*t^3+t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [show 3*(t+1) = 3*t+1+1+1 by omega,List.range_succ,List.range_succ,List.range_succ]
    simp only [S,List.map_append,List.map_cons,List.map_nil,List.sum_append,
      List.sum_cons,List.sum_nil,Nat.add_zero] at ih ⊢
    grind

theorem no_half_three {P : Pt → Prop} (ht : NoThree P) (t : Nat)
    (pos : 0 < t) (f : Nat → Nat) : ¬ Half P (3*t) f := by
  intro h
  have eq := Nat.dvd_add (twice_dvd ht h)
    (show 3*t ∣ 9*t^2 from ⟨3*t,by grind⟩)
  rw [square_sum] at eq
  have d : 3*t ∣ t := (Nat.dvd_add_iff_right
    (show 3*t ∣ 18*t^3 from ⟨6*t^2,by grind⟩)).mpr eq
  have := Nat.le_of_dvd pos d
  omega

#print axioms no_half_three
end Flammenkamp

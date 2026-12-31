module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.word_three_split
import Mathlib.Tactic.Ring
public section
namespace HodgeAtoms
open scoped Classical

/-- Associativity of the signed word splitting when the distinguished letter
is placed in the second factor. -/
theorem seidelWordRegroupRight {J M : Type} [LinearOrder J] [CommRing M]
    (w : List J) (deg : J → ℕ) (α : J) (nb : ℕ) (F : List J → List J → List J → M) :
    let part := fun (v : List J) (U : Finset (Fin v.length)) => (U.sort (· ≤ ·)).map v.get
    let eps := fun (v : List J) (U : Finset (Fin v.length)) =>
      bulkKoszulSign (fun i => (deg (v.get i) : ℤ)) ((U.sort (· ≤ ·) ++ Uᶜ.sort (· ≤ ·)).get)
    let wt := fun (v : List J) => (v.map deg).sum
    (∑ U : Finset (Fin w.length),
      let x := part w U
      let y := part w Uᶜ
      (eps w U : M) * ((-1 : M) ^ (deg α * wt x + nb * (deg α + wt y)) *
        ∑ V : Finset (Fin x.length),
          (((-1 : ℤ) ^ ((nb + deg α + wt y) * wt (part x Vᶜ)) * eps x V : ℤ) : M) *
            F y (part x V) (part x Vᶜ))) =
      ∑ U : Finset (Fin w.length),
        let x := part w U
        let y := part w Uᶜ
        ∑ V : Finset (Fin y.length),
          (((-1 : ℤ) ^ (nb * (deg α + wt y)) * eps (α :: w) (U.image Fin.succ) *
            eps y V : ℤ) : M) * F (part y V) x (part y Vᶜ) := by
  intro part eps wt
  let C := fun (a b : Finset (Fin w.length)) =>
    ∑ x ∈ a, ∑ y ∈ b, if Odd (deg (w.get x)) ∧ Odd (deg (w.get y)) ∧ y < x then 1 else 0
  have sign (U : Finset (Fin w.length)) : eps w U = (-1 : ℤ) ^ C U Uᶜ := by
    dsimp only [eps]
    rw [word_bulkKoszulSign_pair _ (Finset.pairwise_sort _ (· ≤ ·))
      (Finset.pairwise_sort _ (· ≤ ·)), word_monomialCrossCount_sort]
    simp only [C, Int.odd_natCast]
  have cl (a b c : Finset (Fin w.length)) (h : b ⊆ a) :
      C a c = C (a \ b) c + C b c := (Finset.sum_sdiff h).symm
  have cr (a b c : Finset (Fin w.length)) (h : b ⊆ a) :
      C c a = C c (a \ b) + C c b := by
    unfold C
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun x _ => (Finset.sum_sdiff h).symm
  have sub (U : Finset (Fin w.length)) (V : Finset (Fin (part w U).length)) :
      V.image (fun i => (U.sort (· ≤ ·)).get (Fin.cast (List.length_map w.get) i)) ⊆ U := by
    intro x hx
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    exact (Finset.mem_sort (· ≤ ·)).mp (List.mem_iff_get.mpr ⟨_, rfl⟩)
  let D := fun a : Finset (Fin w.length) => ∑ i ∈ a, deg (w.get i)
  let O := fun a : Finset (Fin w.length) => ∑ i ∈ a, if Odd (deg (w.get i)) then 1 else 0
  have eo (a : Finset (Fin w.length)) : Even (O a) ↔ Even (D a) := by
    unfold O D
    induction a using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.sum_insert hi, Nat.even_add, Nat.even_add, ih]
      rcases Nat.even_or_odd (deg (w.get i)) with h | h
      · rw [if_neg (Nat.not_odd_iff_even.mpr h), iff_of_true (by simp : Even (0 : ℕ)) h]
      · rw [if_pos h, iff_of_false (by simp : ¬ Even (1 : ℕ)) (Nat.not_even_iff_odd.mpr h)]
  have swap (a b : Finset (Fin w.length)) (h : Disjoint a b) :
      (-1 : M) ^ (D a * D b) = (-1 : M) ^ C a b * (-1 : M) ^ C b a := by
    have e : C a b + C b a = O a * O b := by
      simpa only [C, O, Int.odd_natCast] using
        word_crossSum_add_swap (fun i => (deg (w.get i) : ℤ)) h
    rw [← pow_add, e]
    apply neg_one_pow_congr
    simp only [Nat.even_mul, eo]
  have alpha (a : Finset (Fin w.length)) :
      (-1 : M) ^ (if Odd (deg α) then O a else 0) = (-1 : M) ^ (deg α * D a) := by
    apply neg_one_pow_congr
    rcases Nat.even_or_odd (deg α) with h | h
    · simp [Nat.even_mul, h, Nat.not_odd_iff_even.mpr h]
    · simp [Nat.even_mul, h, Nat.not_even_iff_odd.mpr h, eo]
  let G := fun a b c =>
    (-1 : M) ^ (nb * (deg α + (D c + D b)) + deg α * D a + C a b + C a c + C b c) *
      F (part w b) (part w a) (part w c)
  have perm : (∑ f : Fin w.length → Fin 3,
      G (Finset.univ.filter fun i => f i = 0) (Finset.univ.filter fun i => f i = 2)
        (Finset.univ.filter fun i => f i = 1)) =
      ∑ f : Fin w.length → Fin 3,
      G (Finset.univ.filter fun i => f i = 0) (Finset.univ.filter fun i => f i = 1)
        (Finset.univ.filter fun i => f i = 2) := by
    let σ := Equiv.swap (1 : Fin 3) 2
    have hz (i : Fin 3) : σ i = 0 ↔ i = 0 := by revert i; decide
    have ho (i : Fin 3) : σ i = 1 ↔ i = 2 := by revert i; decide
    have ht (i : Fin 3) : σ i = 2 ↔ i = 1 := by revert i; decide
    refine Fintype.sum_equiv (Equiv.arrowCongr (Equiv.refl (Fin w.length)) σ) _ _ fun f => ?_
    change _ = G (Finset.univ.filter fun i => σ (f i) = 0)
      (Finset.univ.filter fun i => σ (f i) = 1) (Finset.univ.filter fun i => σ (f i) = 2)
    simp only [hz, ho, ht]
  refine Eq.trans ?_ (((word_threePart_sum_right w (fun a c b => G a b c)).symm.trans
    (perm.trans (word_threePart_sum_left w G))).trans ?_)
  · refine Finset.sum_congr rfl fun U _ => ?_
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun V _ => ?_
    have h := sub U V
    let B := V.image (fun i => (U.sort (· ≤ ·)).get (Fin.cast (List.length_map w.get) i))
    change B ⊆ U at h
    rw [sign U]
    simp only [G, eps, wt, part, word_bulkKoszulSign_subword w deg U V,
      word_subword_get_map w U V, word_subword_get_map w U Vᶜ,
      word_image_compl_sort_get w U V, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one,
      word_subword_deg_sum w deg]
    have hh : Disjoint Uᶜ (U \ B) := Finset.disjoint_left.mpr fun i hi hj =>
      (Finset.mem_compl.mp hi) (Finset.mem_sdiff.mp hj).1
    have twice (n : ℕ) : (-1 : M) ^ (n * 2) = 1 :=
      (show Even (n * 2) from ⟨n, mul_two n⟩).neg_one_pow
    rw [cl _ _ Uᶜ h]
    simp only [D] at *
    rw [show (∑ i ∈ U, deg (w.get i)) =
      (∑ i ∈ U \ B, deg (w.get i)) + ∑ i ∈ B, deg (w.get i) from (Finset.sum_sdiff h).symm]
    simp only [Nat.add_mul, Nat.mul_add, pow_add]
    rw [swap _ _ hh]
    simp only [C, D, B]
    ring_nf
    simp only [twice, mul_one, one_mul]
  · refine Finset.sum_congr rfl fun U _ => ?_
    refine Finset.sum_congr rfl fun V _ => ?_
    have h := sub Uᶜ V
    let B := V.image (fun i => (Uᶜ.sort (· ≤ ·)).get (Fin.cast (List.length_map w.get) i))
    change B ⊆ Uᶜ at h
    simp only [G, eps, wt, part, word_bulkKoszulSign_subword w deg Uᶜ V,
      word_subword_get_map w Uᶜ V, word_subword_get_map w Uᶜ Vᶜ,
      word_image_compl_sort_get w Uᶜ V, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one,
      word_subword_deg_sum w deg]
    have hsign : eps (α :: w) (U.image Fin.succ) = (-1 : ℤ) ^
        (C U Uᶜ + (if Odd (deg α) then O U else 0)) :=
      word_bulkKoszulSign_succ_image α w deg U
    unfold eps at hsign
    rw [hsign, Int.cast_pow, Int.cast_neg, Int.cast_one]
    rw [cr _ _ U h]
    rw [show (∑ i ∈ Uᶜ, deg (w.get i)) =
      (∑ i ∈ Uᶜ \ B, deg (w.get i)) + ∑ i ∈ B, deg (w.get i) from (Finset.sum_sdiff h).symm]
    simp only [pow_add]
    rw [alpha U]
    simp only [C,D,B]
    ring

end HodgeAtoms

module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.word_three_split
import Mathlib.Tactic.Ring
public section
namespace HodgeAtoms
open scoped Classical

/-- Associativity of the signed word splitting when the distinguished letter
is placed in the first factor. -/
theorem seidelWordRegroupLeft {J M : Type} [LinearOrder J] [CommRing M]
    (w : List J) (deg : J → ℕ) (nb : ℕ) (F : List J → List J → List J → M) :
    let part := fun (v : List J) (U : Finset (Fin v.length)) => (U.sort (· ≤ ·)).map v.get
    let eps := fun (v : List J) (U : Finset (Fin v.length)) =>
      bulkKoszulSign (fun i => (deg (v.get i) : ℤ)) ((U.sort (· ≤ ·) ++ Uᶜ.sort (· ≤ ·)).get)
    let wt := fun (v : List J) => (v.map deg).sum
    (∑ U : Finset (Fin w.length),
      let x := part w U
      let y := part w Uᶜ
      (eps w U : M) * ∑ V : Finset (Fin y.length),
        (((-1 : ℤ) ^ (nb * wt (part y Vᶜ)) * eps y V : ℤ) : M) *
          F x (part y V) (part y Vᶜ)) =
      ∑ U : Finset (Fin w.length),
        let x := part w U
        let y := part w Uᶜ
        ∑ V : Finset (Fin x.length),
          (((-1 : ℤ) ^ (nb * wt y) * eps w U * eps x V : ℤ) : M) *
            F (part x V) (part x Vᶜ) y := by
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
  let G := fun a b c =>
    (-1 : M) ^ (nb * wt (part w c) + C a b + C a c + C b c) *
      F (part w a) (part w b) (part w c)
  refine Eq.trans ?_ (((word_threePart_sum_left w G).symm.trans
    (word_threePart_sum_right w G)).trans ?_)
  · refine Finset.sum_congr rfl fun U _ => ?_
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun V _ => ?_
    have h := sub Uᶜ V
    let B := V.image (fun i => (Uᶜ.sort (· ≤ ·)).get (Fin.cast (List.length_map w.get) i))
    change B ⊆ Uᶜ at h
    rw [sign U]
    simp only [G, eps, wt, part, word_bulkKoszulSign_subword w deg Uᶜ V,
      word_subword_get_map w Uᶜ V, word_subword_get_map w Uᶜ Vᶜ,
      word_image_compl_sort_get w Uᶜ V, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one]
    rw [cr _ _ U h]
    simp only [pow_add, C, B]
    ac_rfl
  · refine Finset.sum_congr rfl fun U _ => ?_
    refine Finset.sum_congr rfl fun V _ => ?_
    have h := sub U V
    let B := V.image (fun i => (U.sort (· ≤ ·)).get (Fin.cast (List.length_map w.get) i))
    change B ⊆ U at h
    rw [sign U]
    simp only [G, eps, wt, part, word_bulkKoszulSign_subword w deg U V,
      word_subword_get_map w U V, word_subword_get_map w U Vᶜ,
      word_image_compl_sort_get w U V, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one]
    rw [cl _ _ Uᶜ h]
    simp only [pow_add, C, B]
    ac_rfl

end HodgeAtoms

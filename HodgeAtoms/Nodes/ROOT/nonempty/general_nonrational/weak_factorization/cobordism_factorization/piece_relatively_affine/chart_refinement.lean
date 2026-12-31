module

public import Mathlib.AlgebraicGeometry.Restrict
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.piece_relatively_affine.chart_gluing

/-!
# Agreement of a family of morphisms on open subschemes by common refinements
-/

public section

open AlgebraicGeometry CategoryTheory

namespace HodgeAtoms

universe u

/-- Let `F i : U i ⟶ Z` be morphisms from open subschemes `U i` of `X`. If every point of
`U i ⊓ U k` lies in some `U j`, contained in `U i` and in `U k`, such that `F j` is the restriction
of `F i` and of `F k`, then `F i` and `F k` agree on `U i ⊓ U k`. -/
theorem homOfLE_comp_eq_of_refinement {X Z : Scheme.{u}} {I : Type*} (U : I → X.Opens)
    (F : ∀ i, (U i).toScheme ⟶ Z)
    (h : ∀ i k, ∀ x ∈ U i ⊓ U k, ∃ j, x ∈ U j ∧ (∃ hi : U j ≤ U i, X.homOfLE hi ≫ F i = F j) ∧
      ∃ hk : U j ≤ U k, X.homOfLE hk ≫ F k = F j) (i k : I) :
    X.homOfLE (inf_le_left : U i ⊓ U k ≤ U i) ≫ F i =
      X.homOfLE (inf_le_right : U i ⊓ U k ≤ U k) ≫ F k := by
  apply homOfLE_hom_ext_of_forall_mem
  intro x hx
  obtain ⟨j, hj, ⟨hi, hFi⟩, hk, hFk⟩ := h i k x hx
  refine ⟨U j, le_inf hi hk, hj, ?_⟩
  rw [Scheme.homOfLE_homOfLE_assoc, Scheme.homOfLE_homOfLE_assoc, hFi, hFk]

end HodgeAtoms

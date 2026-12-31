module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.FiniteLocallyFreeProjectionFormula
public import Mathlib.CategoryTheory.Monoidal.Category
public import Mathlib.CategoryTheory.Monoidal.Functor
public import StacksFrontier.CategoryTheory.Adjunction.ProjectionFormulaMap
import HodgeAtoms.Nodes.Concepts.FiniteLocallyFreeProjectionFormula.api
import StacksFrontier.AlgebraicGeometry.Duality.ProjectionFormulaAdjunctionTranspose

public section

namespace HodgeAtoms.Stack

open CategoryTheory
open scoped MonoidalCategory

universe u v

/-- For a strong monoidal functor `L` with right adjoint `R`, the abstract
adjunction tensor map for the uncurried tensor products and a comparison `μ`
whose components are the oplax structure `δ L` is the canonical projection
morphism `finiteLocallyFreeProjectionFormula L R adj`. -/
@[blueprint "adjunction_tensor_map_eq_finite_locally_free_projection_formula"]
theorem adjunctionTensorMap_eq_finiteLocallyFreeProjectionFormula
    {C : Type u} {D : Type v}
    [Category.{u} C] [Category.{v} D]
    [MonoidalCategory C] [MonoidalCategory D]
    (L : C ⥤ D) [L.Monoidal] (R : D ⥤ C) (adj : L ⊣ R)
    (μ : MonoidalCategory.tensor C ⋙ L ⟶ L.prod L ⋙ MonoidalCategory.tensor D)
    (hμ : ∀ X Y : C, μ.app (X, Y) = Functor.OplaxMonoidal.δ L X Y)
    (M : D) (K : C) :
    Stacks.CategoryTheory.adjunctionTensorMap adj (MonoidalCategory.tensor C)
        (MonoidalCategory.tensor D) μ M K
      = HodgeAtoms.Nodes.Concepts.finiteLocallyFreeProjectionFormula L R adj M K := by
  refine Stacks.AlgebraicGeometry.ProjectionFormula.eq_adjunctionTensorMap_of_map_comp_counit
    adj (MonoidalCategory.tensor C) (MonoidalCategory.tensor D) μ M K _ ?_
  show L.map (HodgeAtoms.Nodes.Concepts.finiteLocallyFreeProjectionFormula L R adj M K)
        ≫ adj.counit.app (M ⊗ L.obj K)
      = μ.app (R.obj M, K) ≫ (adj.counit.app M ⊗ₘ 𝟙 (L.obj K))
  rw [HodgeAtoms.Nodes.Concepts.finiteLocallyFreeProjectionFormula_transpose, hμ,
    ← Functor.Monoidal.μIso_inv]

end HodgeAtoms.Stack

module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeConjecture.Mathlib.Analysis.NormedSpace.WedgeCovectors

public import TauCeti.Algebra.Category.ModuleCat.Sheaf.ExteriorPower.Basic

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.canonical_section.canonical_sheaf_analytification.holomorphic_forms_exterior_power.wedge_alternating
import TauCeti.Geometry.Manifold.Complex.StructureSheaf.LineBundle.Basic
@[expose] public section
open scoped Manifold ContDiff HodgeAtoms.ExteriorPower
open CategoryTheory TopologicalSpace Opposite Bundle
namespace HodgeAtoms


variable (n p : ℕ) (Y : Type) [TopologicalSpace Y] [T2Space Y]
  [SecondCountableTopology Y] [ChartedSpace (Fin n → ℂ) Y]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) ω Y]




/-- Evaluating the determinant wedge on tangent vectors gives their matrix of pairings. -/
theorem holomorphicDeterminantWedgeSection_apply_det (V : Opens Y)
    (α : Fin p → (holomorphicFormSheaf n 1 Y).val.obj (op V))
    (y : V) (v : Fin p → Fin n → ℂ) :
    holomorphicFormValue n p Y V (holomorphicDeterminantWedgeSection n p Y V α) y v =
      Matrix.det (Matrix.of fun k l : Fin p =>
        holomorphicFormValue n 1 Y V (α k) y (fun _ => v l)) := by
  rw [holomorphicDeterminantWedgeSection_value]
  exact ContinuousAlternatingMap.wedgeCovectors_apply_eq_det (𝕜 := ℂ) _ v

end HodgeAtoms

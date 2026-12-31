module

public meta import HodgeAtoms.Blueprint.Attr
public import StacksFrontier.AlgebraicGeometry.Variety.Curve.Degree
public import TauCeti.AlgebraicGeometry.Cohomology.EulerCharacteristic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.finsum_cohomology_eq_euler_char_below

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace

universe u

namespace HodgeAtoms.BlowupCoefficientRings

/-- On a proper scheme of dimension at most one over a field, the StacksFrontier degree
`invertibleCurveDegree` of an invertible module equals the difference of the degree-two
truncated Euler characteristics in the TauCeti spelling. -/
@[blueprint "invertible_curve_degree_eq_euler_char_below_sub"]
theorem invertibleCurveDegree_eq_eulerCharBelow_sub
    {k : Type u} [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]
    [IsProper (X ↘ Spec (.of k))]
    (hdim : topologicalKrullDim X ≤ 1) (L : X.Modules)
    [Stacks.AlgebraicGeometry.SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.property L] :
    Stacks.AlgebraicGeometry.invertibleCurveDegree k (X ↘ Spec (.of k)) hdim L =
      Scheme.Modules.eulerCharBelow k X L 2 -
        Scheme.Modules.eulerCharBelow k X (SheafOfModules.unit X.ringCatSheaf) 2 := by
  unfold Stacks.AlgebraicGeometry.invertibleCurveDegree
  exact congrArg₂ (fun a b : ℤ => a - b)
    (finsum_cohomologyOverField_eq_eulerCharBelow hdim L)
    (finsum_cohomologyOverField_eq_eulerCharBelow hdim (SheafOfModules.unit X.ringCatSheaf))

end HodgeAtoms.BlowupCoefficientRings

module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import HodgeConjecture.Definitions.AlgebraicGeometry.ProjectiveSpace
public import Mathlib.Analysis.Complex.Basic
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.RelativeDimension

/-!
# Dimension of a smooth complex variety
-/

public section

open CategoryTheory AlgebraicGeometry

namespace HodgeAtoms

/-- Let `Y` be an integral projective complex scheme which is smooth of relative dimension `d`
over `Spec ℂ`. Then the Krull dimension of the underlying space of `Y` equals `d`. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_axioms.tangent_first_chern_classChild2"]
theorem topologicalKrullDim_eq_of_smoothOfRelativeDimension (Y : Over (Spec ↧ℂ)) (d : ℕ)
    [AlgebraicGeometry.IsIntegral Y.left] [IsProjective Y.hom] [SmoothOfRelativeDimension d Y.hom] :
    topologicalKrullDim Y.left = d := by
  exact TauCeti.AlgebraicGeometry.topologicalKrullDim_eq_of_smoothOfRelativeDimension
    (k := ℂ) (f := Y.hom)

end HodgeAtoms

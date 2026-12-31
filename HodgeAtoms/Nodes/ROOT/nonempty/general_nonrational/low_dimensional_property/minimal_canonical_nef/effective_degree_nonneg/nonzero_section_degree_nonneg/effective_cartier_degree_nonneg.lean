module

public meta import HodgeAtoms.Blueprint.Attr

public import Hironaka.Scheme.BlowUp.BlowUpAlong.Defs
public import Hironaka.Scheme.Modules.IdealSheaf
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.Basic.Complex.Basic
public import TauCeti.AlgebraicGeometry.Cohomology.EulerCharacteristic
public import TauCeti.AlgebraicGeometry.Modules.Tensor.Product
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.effective_degree_nonneg.nonzero_section_degree_nonneg.effective_cartier_degree_nonneg.euler_difference_is_divisor_length

public section

open AlgebraicGeometry CategoryTheory MonoidalCategory MonoidalClosed

namespace HodgeAtoms

/-- Let `X` be a proper integral scheme over `ℂ` whose underlying topological space has dimension
one, and let `D` be an effective Cartier divisor on `X`, represented by its ideal sheaf
`D.toModules`. The associated invertible sheaf is `O_X(D) = Hom(I_D, O_X)`. In this statement its
degree is the cutoff Euler difference
`Scheme.Modules.eulerCharBelow ℂ X O_D 2 - Scheme.Modules.eulerCharBelow ℂ X OX 2`.
For coherent sheaves on a proper scheme of dimension one, this cutoff computes the usual coherent
Euler-characteristic difference because cohomology is finite-dimensional and vanishes in degrees
at least two. This cutoff degree is nonnegative (Stacks Project, Lemma 33.44.9, Tag 0AYY). -/
@[blueprint "ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.effective_degree_nonneg.nonzero_section_degree_nonneg.effective_cartier_degree_nonneg"]
theorem effective_cartier_degree_nonneg
    (X : Scheme.{0}) [X.Over (Spec (.of ℂ))] [IsIntegral X]
    [IsProper (X ↘ Spec (.of ℂ))]
    (hcurve : topologicalKrullDim X = 1)
    (D : X.IdealSheafData) (hD : D.IsEffectiveCartierIdeal) :
    let OX : X.Modules := SheafOfModules.unit X.ringCatSheaf
    let O_D : X.Modules := (ihom D.toModules).obj OX
    0 ≤ Scheme.Modules.eulerCharBelow ℂ X O_D 2 - Scheme.Modules.eulerCharBelow ℂ X OX 2 := by
  have hlength :=
    euler_difference_is_divisor_length X (le_of_eq hcurve) D hD
  dsimp only at hlength ⊢
  rw [hlength.2]
  exact Int.natCast_nonneg _

end HodgeAtoms

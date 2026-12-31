module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.pairing_extension
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.tau_ceti_poincare_pairing
public import HodgeAtoms.Nodes.«def».iritani.borel_trivial_action_localized_equiv
public import Mathlib.RingTheory.PolynomialAlgebra
import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.cup_power.graded_cohomology_ring_public.singularCohomologyGAlgebra
import Mathlib.Algebra.Module.GradedModule
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.CategoryTheory.Bicategory.End
import Mathlib.CategoryTheory.Bicategory.Opposites
import Mathlib.CategoryTheory.Limits.FunctorCategory.Shapes.Products
import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod
import Mathlib.CategoryTheory.Preadditive.Comma
import Mathlib.LinearAlgebra.FreeProduct.Basic
import Mathlib.LinearAlgebra.TensorProduct.Graded.External
public import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.Ideal.NatInt
public import Other.AlgebraicGeometry.SmoothProjectiveVariety

public noncomputable section

open AlgebraicGeometry CategoryTheory

namespace HodgeAtoms

/-- The pairing `P_Y(f, g) = ∫_Y f(-z) ∪ g(z)` on `H^*(Y; ℂ)[z]` of a smooth projective
complex variety. The coefficients are even, so no sign is added to the Poincaré pairing. -/
@[blueprint "z_poincare_pairing"]
def zPoincarePairing (Y : SmoothProjectiveComplexVariety)
    (f g : Polynomial (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ)) : Polynomial ℂ :=
  let H := OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ
  letI : SmoothOfRelativeDimension (TopologicalSpace.dim Y.over.left) Y.over.hom :=
    inferInstanceAs (SmoothOfRelativeDimension (TopologicalSpace.dim Y.over.left) Y.over.hom)
  gradedPairingExtension
    (tauCetiPoincarePairing (TopologicalSpace.dim Y.over.left) Y.over)
    (Polynomial.aeval (-Polynomial.X : Polynomial ℂ)).toLinearMap LinearMap.id
    (polyEquivTensor ℂ H f) (polyEquivTensor ℂ H g)

end HodgeAtoms

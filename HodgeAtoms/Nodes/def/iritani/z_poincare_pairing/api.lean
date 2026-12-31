module

public import HodgeAtoms.Nodes.«def».iritani.z_poincare_pairing
import all HodgeAtoms.Nodes.«def».iritani.z_poincare_pairing
import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.pairing_extension
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.tau_ceti_poincare_pairing
public import Mathlib.Algebra.Module.GradedModule
public import Mathlib.CategoryTheory.Bicategory.Opposites
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Shapes.Products
public import Mathlib.CategoryTheory.Preadditive.Comma
public import Mathlib.LinearAlgebra.FreeProduct.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Graded.External

public section

open AlgebraicGeometry CategoryTheory

namespace HodgeAtoms

/-- `zPoincarePairing` is the graded scalar extension of the Poincaré pairing with `z ↦ -z` in the
first input. -/
theorem zPoincarePairing_def (Y : SmoothProjectiveComplexVariety)
    (f g : Polynomial (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ)) :
    letI : SmoothOfRelativeDimension (TopologicalSpace.dim Y.over.left) Y.over.hom :=
      inferInstanceAs (SmoothOfRelativeDimension (TopologicalSpace.dim Y.over.left) Y.over.hom)
    zPoincarePairing Y f g = gradedPairingExtension
      (tauCetiPoincarePairing (TopologicalSpace.dim Y.over.left) Y.over)
      (Polynomial.aeval (-Polynomial.X : Polynomial ℂ)).toLinearMap LinearMap.id
      (polyEquivTensor ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ) f)
      (polyEquivTensor ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ) g) := by
  rfl

end HodgeAtoms

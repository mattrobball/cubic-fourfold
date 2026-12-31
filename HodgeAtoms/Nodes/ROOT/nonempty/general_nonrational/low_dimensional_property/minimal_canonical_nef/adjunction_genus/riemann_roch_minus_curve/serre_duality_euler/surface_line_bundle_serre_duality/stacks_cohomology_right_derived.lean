module

public meta import HodgeAtoms.Blueprint.Attr
public import StacksFrontier.AlgebraicGeometry.Duality.ProperOverField.SerreDualityLocallyFree
public import StacksFrontier.AlgebraicGeometry.AffineCohomologyVanishing.AffineBase

public section
open CategoryTheory AlgebraicGeometry

attribute [local instance] HasDerivedCategory.standard

namespace HodgeAtoms

universe u

/-- The Stacks cohomology module of a module placed in degree zero is the right derived
global-sections module in natural degrees. -/
@[blueprint "ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.adjunction_genus.riemann_roch_minus_curve.serre_duality_euler.surface_line_bundle_serre_duality.stacks_cohomology_right_derived"]
theorem surfaceStacksCohomologyRightDerived {X : Scheme.{u}} (M : X.Modules) (i : ℕ) :
    Nonempty (Stacks.Cohomology.DerivedGlobalCupProduct.cohomologyModule
      (Stacks.Duality.singleModule M) (i : ℤ) ≅
      ((Stacks.Cohomology.AffineBase.moduleGlobalSections X).rightDerived i).obj M) := by
  refine ⟨(Stacks.Duality.homologyBaseSectionsSingleIso (X := X) (i : ℤ)).app M |>.trans ?_⟩
  exact Stacks.CategoryTheory.rightDerivedPlusObjIso
    (Stacks.Cohomology.DerivedSectionsLeray.sectionsOverOpen X.toRingedSpace ⊤) M i

end HodgeAtoms

end

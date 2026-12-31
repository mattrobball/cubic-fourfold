module

public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import TauCeti.AlgebraicGeometry.LineBundle.Pullback
import all TauCeti.AlgebraicGeometry.LineBundle.Pullback

public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme

namespace HodgeAtoms

/-- The hom of the symmetric local trivialization pulled back along `g` is the
restriction–pullback comparison at `L`, followed by the pullback of `E`, followed
by the pullback-of-the-structure-sheaf isomorphism along `g.resLE U (g ⁻¹ᵁ U) le_rfl`. -/
theorem unitIsoRestrictPullback_symm_inv
    {X Y : Scheme} (g : Y ⟶ X) (L : X.Modules) (U : X.Opens)
    (E : L.restrict U.ι ≅ SheafOfModules.unit U.toScheme.ringCatSheaf) :
    (Modules.unitIsoRestrictPullback g le_rfl E.symm).inv =
      (AlgebraicGeometry.Scheme.Modules.restrictPullbackIso g U (g ⁻¹ᵁ U) le_rfl).hom.app L ≫
        (Modules.pullback (g.resLE U (g ⁻¹ᵁ U) le_rfl)).map E.hom ≫
        (Modules.pullbackObjUnitIso (g.resLE U (g ⁻¹ᵁ U) le_rfl)).hom := by
  rfl

end HodgeAtoms

module
public import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_exists.scheme_cone_comparison
public section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped AlgebraicGeometry
namespace HodgeAtoms.Stack
universe u

/-- The conormal linear forms agree when the source chart projection is identified
with the cone projection and the two charts commute on the special fibres. -/
theorem coneSpecialization_towerForms
    {U_Y U_Z T_Y T_Z : Scheme.{u}}
    {i_Y : U_Y ⟶ T_Y} {i_Z : U_Z ⟶ T_Z}
    [AlgebraicGeometry.IsClosedImmersion i_Y] [AlgebraicGeometry.IsClosedImmersion i_Z]
    {h : U_Z ⟶ U_Y} {r : T_Z ⟶ T_Y} (sq : i_Z ≫ r = h ≫ i_Y)
    (m : (Scheme.IdealSheafData.deformationSpace i_Z.ker).left ⟶
      (Scheme.IdealSheafData.deformationSpace i_Y.ker).left)
    (hm : m ≫ (Scheme.IdealSheafData.deformationSpace i_Y.ker).hom =
      (Scheme.IdealSheafData.deformationSpace i_Z.ker).hom ≫ AffineSpace.map PUnit.{u + 1} r)
    (s_Y : (Over.mk i_Y.normalConeToBase).left ⟶
      (Scheme.IdealSheafData.deformationSpace i_Y.ker).left)
    (hs_Y : IsCanonicalDeformationSpecialFibre i_Y s_Y)
    (s_Z : (Over.mk i_Z.normalConeToBase).left ⟶
      (Scheme.IdealSheafData.deformationSpace i_Z.ker).left)
    (hs_Z : IsCanonicalDeformationSpecialFibre i_Z s_Z)
    {f : (Over.mk i_Z.normalConeToBase).left ⟶ U_Z} (hf : f = i_Z.normalConeToBase)
    (p : (Over.map h).obj (Over.mk f) ⟶ Over.mk i_Y.normalConeToBase)
    (p' : Over.mk f ⟶ Over.mk i_Z.normalConeToBase) (hp' : p'.left = 𝟙 _)
    (hp : p.left ≫ s_Y = s_Z ≫ m) :
    relativeSpecSymmetricAlgebraPullbackHomEquiv i_Y.conormal
        ((Over.map h).obj (Over.mk f))
        (p ≫ (MorphismProperty.Over.forget _ _ U_Y).map i_Y.normalConeToNormalSheafOver) =
      (Scheme.Modules.pullbackComp f h).inv.app i_Y.conormal.obj ≫
        (Scheme.Modules.pullback f).map (conormalSquareMap sq) ≫
          relativeSpecSymmetricAlgebraPullbackHomEquiv i_Z.conormal (Over.mk f)
            (p' ≫ (MorphismProperty.Over.forget _ _ U_Z).map i_Z.normalConeToNormalSheafOver) := by
  subst f
  have e : p' = 𝟙 (Over.mk i_Z.normalConeToBase) := Over.OverMorphism.ext hp'
  erw [e, Category.id_comp]
  exact scheme_normalCone_linearForm_of_square sq m hm s_Y hs_Y s_Z hs_Z p hp
end HodgeAtoms.Stack

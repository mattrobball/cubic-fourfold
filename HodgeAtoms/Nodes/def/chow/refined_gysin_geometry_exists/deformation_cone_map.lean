module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_public.IsCanonicalDeformationSpecialFibre
public import TauCeti.AlgebraicGeometry.NormalCone.Pullback
import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_exists.scheme_cone_comparison
import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_exists.cone_pullback_linear_form

public section

open CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- Every deformation comparison over the indicated affine-line map restricts
on canonical special fibres to the canonical map of normal cones. -/
theorem normalConeToPullback_comp_specialFibre
    {U_Y U_Z T_Y T_Z : Scheme.{u}}
    {i_Y : U_Y ⟶ T_Y} {i_Z : U_Z ⟶ T_Z}
    [AlgebraicGeometry.IsClosedImmersion i_Y] [AlgebraicGeometry.IsClosedImmersion i_Z]
    {h : U_Z ⟶ U_Y} {r : T_Z ⟶ T_Y} (sq : IsPullback i_Z h r i_Y)
    (m : (Scheme.IdealSheafData.deformationSpace i_Z.ker).left ⟶
      (Scheme.IdealSheafData.deformationSpace i_Y.ker).left)
    (hm : m ≫ (Scheme.IdealSheafData.deformationSpace i_Y.ker).hom =
      (Scheme.IdealSheafData.deformationSpace i_Z.ker).hom ≫ AffineSpace.map PUnit.{u + 1} r)
    (s_Y : (Over.mk i_Y.normalConeToBase).left ⟶
      (Scheme.IdealSheafData.deformationSpace i_Y.ker).left)
    (hs_Y : IsCanonicalDeformationSpecialFibre i_Y s_Y)
    (s_Z : (Over.mk i_Z.normalConeToBase).left ⟶
      (Scheme.IdealSheafData.deformationSpace i_Z.ker).left)
    (hs_Z : IsCanonicalDeformationSpecialFibre i_Z s_Z) :
    (Scheme.Hom.normalConeToPullback sq ≫ pullback.fst _ _) ≫ s_Y = s_Z ≫ m := by
  obtain ⟨p, hp, -⟩ := scheme_normalCone_exists_lift_of_deformationComparison
    sq m hm s_Y hs_Y s_Z hs_Z
  obtain ⟨q, hq, hlin⟩ := exists_normalCone_pullback_linearForm sq
  have hpLin := scheme_normalCone_linearForm_of_deformationComparison
    sq m hm s_Y hs_Y s_Z hs_Z p hp
  have he := (relativeSpecSymmetricAlgebraPullbackHomEquiv i_Y.conormal
    ((Over.map h).obj (Over.mk i_Z.normalConeToBase))).injective (hlin.trans hpLin.symm)
  have hc : q.left ≫ i_Y.normalConeToNormalSheaf = p.left ≫ i_Y.normalConeToNormalSheaf :=
    by
      rw [← Scheme.Hom.normalConeToNormalSheafOver_left]
      exact congrArg (fun a => a.left) he
  have hqp : q.left = p.left := (cancel_mono i_Y.normalConeToNormalSheaf).mp hc
  exact (congrArg (· ≫ s_Y) (hq.symm.trans hqp)).trans hp

end HodgeAtoms.Stack

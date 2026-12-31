module

public import HodgeAtoms.Nodes.«def».chow.extended_rees_algebra.param_mem_nonZeroDivisors_of_saturation
public import HodgeAtoms.Nodes.«def».chow.deformation_space
public import HodgeAtoms.Nodes.«def».chow.deformation_special_fibre.affine.api
import HodgeAtoms.Nodes.«def».chow.deformation_space.api
import TauCeti.AlgebraicGeometry.RelativeSpec.Basic

public section

open CategoryTheory AlgebraicGeometry
open scoped AlgebraicGeometry
namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false in
/-- The top affine chart of the deformation is an isomorphism, with the
original structure map and positive Laurent parameter. -/
theorem regularSpecialization_reesTop {X B : Scheme.{0}} [IsAffine X]
    (I : X.IdealSheafData) (b : X ⟶ B) :
    let W : X.AffineZariskiSite := ⟨⊤, isAffineOpen_top X⟩
    let J := I.ideal ⟨⊤, isAffineOpen_top X⟩
    let E := Scheme.AffineZariskiSite.relativeGluingData
      (Scheme.IdealSheafData.extReesStructureMap_coequifibered I)
    let D := Scheme.IdealSheafData.deformationSpace I
    let c : Spec (CommRingCat.of (extendedReesAlgebra J)) ⟶ D.left := E.cover.f W
    IsIso c ∧
      c ≫ D.hom ≫ (𝔸(PUnit.{1}; X) ↘ X) =
        Spec.map (CommRingCat.ofHom (algebraMap Γ(X, ⊤) (extendedReesAlgebra J))) ≫ X.isoSpec.inv ∧
      (c ≫ D.hom ≫ AffineSpace.map PUnit.{1} b).appTop (AffineSpace.coord B PUnit.unit) =
        (Scheme.ΓSpecIso (CommRingCat.of (extendedReesAlgebra J))).inv (extendedReesAlgebra.param J) := by
  intro W J E D c
  refine ⟨?_, ?_, ?_⟩
  · let H := Scheme.IdealSheafData.extReesStructureMap_coequifibered I
    have hrange : (E.cover.f W).opensRange = ⊤ := by
      rw [← Scheme.AffineZariskiSite.relativeGluingData_toBase_preimage H W]
      exact Scheme.Hom.preimage_top E.toBase
    let : IsOpenImmersion (E.cover.f W) :=
      Scheme.AffineZariskiSite.isOpenImmersion_relativeGluingData_cover_f H W
    exact isIso_of_isOpenImmersion_of_opensRange_eq_top (E.cover.f W) hrange
  · rw [← IsAffineOpen.fromSpec_top]
    exact (Scheme.IdealSheafData.deformationSpace_chart_base I W).trans (Category.assoc _ _ _)
  · rw [← Category.assoc, Scheme.Hom.comp_appTop, CommRingCat.comp_apply,
      AffineSpace.map_appTop_coord, AffineSpace.coord, ← AffineSpace.toSpecMvPolyIntEquiv_comp,
      Category.assoc]
    have hp : c ≫ D.hom ≫ AffineSpace.toSpecMvPoly PUnit.{1} X =
        Spec.map (Scheme.IdealSheafData.extReesParam I W) :=
      Scheme.IdealSheafData.deformationSpace_chart_parameter I W
    rw [hp, AffineSpace.toSpecMvPolyIntEquiv_apply, ← CommRingCat.comp_apply,
      ← Scheme.ΓSpecIso_inv_naturality, CommRingCat.comp_apply]
    apply congrArg (fun z => (Scheme.ΓSpecIso (CommRingCat.of (extendedReesAlgebra J))).inv z)
    exact Subtype.ext ((Scheme.IdealSheafData.extReesParam_X I W PUnit.unit).trans
      (extendedReesAlgebra.param_coe J).symm)

end HodgeAtoms.Stack

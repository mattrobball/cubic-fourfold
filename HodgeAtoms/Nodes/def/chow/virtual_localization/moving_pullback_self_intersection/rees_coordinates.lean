module

public import HodgeAtoms.Nodes.«def».chow.deformation_space
import HodgeAtoms.Nodes.«def».chow.deformation_space.api
import HodgeAtoms.Nodes.«def».chow.deformation_special_fibre.affine.api
public import HodgeAtoms.Nodes.«def».chow.extended_rees_algebra.param_mem_nonZeroDivisors_of_saturation
import TauCeti.AlgebraicGeometry.AffineScheme.Basic
import TauCeti.AlgebraicGeometry.RelativeSpec.Basic

public section

open CategoryTheory AlgebraicGeometry
open scoped AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- Coordinates on the canonical top chart of an affine deformation. -/
theorem rees_top_coordinates {T : Scheme.{u}} [IsAffine T] (I : T.IdealSheafData) :
    let W : T.AffineZariskiSite := ⟨⊤, isAffineOpen_top T⟩
    let J := I.ideal ⟨W.1, W.2⟩
    let c : Spec (CommRingCat.of (extendedReesAlgebra J)) ⟶ (Scheme.IdealSheafData.deformationSpace I).left :=
      (Scheme.AffineZariskiSite.relativeGluingData
      (Scheme.IdealSheafData.extReesStructureMap_coequifibered I)).cover.f W
    let d := Scheme.IdealSheafData.deformationSpace I
    IsIso c ∧
    (c ≫ d.hom ≫ (𝔸(PUnit.{u + 1}; T) ↘ T)).appTop =
      CommRingCat.ofHom (algebraMap Γ(T, W.1) (extendedReesAlgebra J)) ≫
        (Scheme.ΓSpecIso _).inv ∧
    (c ≫ d.hom).appTop (AffineSpace.coord T PUnit.unit) =
      (Scheme.ΓSpecIso _).inv (extendedReesAlgebra.param J) := by
  intro W J c d
  let H := Scheme.IdealSheafData.extReesStructureMap_coequifibered I
  let E := Scheme.AffineZariskiSite.relativeGluingData H
  let a := CommRingCat.ofHom (algebraMap Γ(T, W.1) (extendedReesAlgebra J))
  have h : IsPullback c (Spec.map a ≫ W.2.isoSpec.inv) E.toBase W.1.ι :=
    (Scheme.AffineZariskiSite.isPullback_relativeGluingData_cover H W).flip
  refine ⟨h.flip.isIso_snd_of_isIso
    ⟨⟨T.topIso.inv, Scheme.ι_toIso_inv T, Scheme.toIso_inv_ι T⟩⟩, ?_, ?_⟩
  · have hb : d.hom ≫ (𝔸(PUnit.{u + 1}; T) ↘ T) = E.toBase :=
      Scheme.IdealSheafData.deformationSpace_base I
    have he : W.2.isoSpec.inv ≫ W.1.ι = T.isoSpec.inv := IsAffineOpen.fromSpec_top
    erw [hb, h.w, Category.assoc, he, Scheme.Hom.comp_appTop,
      Scheme.isoSpec_inv_appTop, ← Scheme.ΓSpecIso_inv_naturality]
  · have hp : c ≫ d.hom ≫ AffineSpace.toSpecMvPoly PUnit.{u + 1} T =
        Spec.map (Scheme.IdealSheafData.extReesParam I W) :=
      Scheme.IdealSheafData.deformationSpace_chart_parameter I W
    erw [AffineSpace.coord, ← AffineSpace.toSpecMvPolyIntEquiv_comp, Category.assoc, hp,
      AffineSpace.toSpecMvPolyIntEquiv_apply, ← CommRingCat.comp_apply,
      ← Scheme.ΓSpecIso_inv_naturality, CommRingCat.comp_apply]
    refine congrArg (fun z => (Scheme.ΓSpecIso (CommRingCat.of (extendedReesAlgebra J))).inv z) ?_
    apply Subtype.ext
    exact (Scheme.IdealSheafData.extReesParam_X I W PUnit.unit).trans
      (extendedReesAlgebra.param_coe J).symm

end HodgeAtoms.Stack

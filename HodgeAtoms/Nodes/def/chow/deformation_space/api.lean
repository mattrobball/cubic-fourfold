module
public import HodgeAtoms.Nodes.«def».chow.deformation_space
import all HodgeAtoms.Nodes.«def».chow.deformation_space

/-! The affine chart maps of the deformation space. -/

public section
universe u
namespace HodgeAtoms
open AlgebraicGeometry CategoryTheory Limits
variable {X : Scheme.{u}}

/-- The map to the affine line lies over the structure map of the glued spectrum. -/
theorem Scheme.IdealSheafData.deformationSpace_base (I : X.IdealSheafData) :
    let E := Scheme.AffineZariskiSite.relativeGluingData
      (Scheme.IdealSheafData.extReesStructureMap_coequifibered I)
    letI : (E.functor ⋙ Scheme.forget).IsLocallyDirected :=
      Scheme.Cover.RelativeGluingData.instIsLocallyDirectedI₀CompFunctorForgetOfIsThin ..
    (Scheme.IdealSheafData.deformationSpace I).hom ≫ (𝔸(PUnit.{u + 1}; X) ↘ X) = E.toBase := by
  let E := Scheme.AffineZariskiSite.relativeGluingData
    (Scheme.IdealSheafData.extReesStructureMap_coequifibered I)
  letI : (E.functor ⋙ Scheme.forget).IsLocallyDirected :=
    Scheme.Cover.RelativeGluingData.instIsLocallyDirectedI₀CompFunctorForgetOfIsThin ..
  change pullback.lift E.toBase _ _ ≫ pullback.fst _ _ = E.toBase
  exact pullback.lift_fst _ _ _

/-- On a chart the deformation-space map to the base is the chart structure map. -/
theorem Scheme.IdealSheafData.deformationSpace_chart_base (I : X.IdealSheafData)
    (W : X.AffineZariskiSite) :
    let E := Scheme.AffineZariskiSite.relativeGluingData
      (Scheme.IdealSheafData.extReesStructureMap_coequifibered I)
    letI : (E.functor ⋙ Scheme.forget).IsLocallyDirected :=
      Scheme.Cover.RelativeGluingData.instIsLocallyDirectedI₀CompFunctorForgetOfIsThin ..
    colimit.ι E.functor W ≫ (Scheme.IdealSheafData.deformationSpace I).hom ≫
      (𝔸(PUnit.{u + 1}; X) ↘ X) = E.natTrans.app W ≫
        (Scheme.AffineZariskiSite.directedCover X).f W := by
  let E := Scheme.AffineZariskiSite.relativeGluingData
    (Scheme.IdealSheafData.extReesStructureMap_coequifibered I)
  letI : (E.functor ⋙ Scheme.forget).IsLocallyDirected :=
    Scheme.Cover.RelativeGluingData.instIsLocallyDirectedI₀CompFunctorForgetOfIsThin ..
  change colimit.ι E.functor W ≫ (pullback.lift E.toBase _ _ ≫ pullback.fst _ _) = _
  rw [pullback.lift_fst]
  exact E.ι_toBase W

/-- On a chart the deformation parameter is the specified extended Rees parameter. -/
theorem Scheme.IdealSheafData.deformationSpace_chart_parameter (I : X.IdealSheafData)
    (W : X.AffineZariskiSite) :
    let E := Scheme.AffineZariskiSite.relativeGluingData
      (Scheme.IdealSheafData.extReesStructureMap_coequifibered I)
    letI : (E.functor ⋙ Scheme.forget).IsLocallyDirected :=
      Scheme.Cover.RelativeGluingData.instIsLocallyDirectedI₀CompFunctorForgetOfIsThin ..
    colimit.ι E.functor W ≫ (Scheme.IdealSheafData.deformationSpace I).hom ≫
      AffineSpace.toSpecMvPoly PUnit.{u + 1} X =
        Spec.map (Scheme.IdealSheafData.extReesParam I W) := by
  let E := Scheme.AffineZariskiSite.relativeGluingData
    (Scheme.IdealSheafData.extReesStructureMap_coequifibered I)
  letI : (E.functor ⋙ Scheme.forget).IsLocallyDirected :=
    Scheme.Cover.RelativeGluingData.instIsLocallyDirectedI₀CompFunctorForgetOfIsThin ..
  change colimit.ι E.functor W ≫ (pullback.lift E.toBase _ _ ≫ pullback.snd _ _) = _
  rw [pullback.lift_snd, colimit.ι_desc]

/-- The parameter sends the polynomial variable to the positive Laurent monomial. -/
theorem Scheme.IdealSheafData.extReesParam_X (I : X.IdealSheafData)
    (W : X.AffineZariskiSite) (j : PUnit.{u + 1}) :
    let t : extendedReesAlgebra (I.ideal ⟨W.1, W.2⟩) :=
      (Scheme.IdealSheafData.extReesParam I W).hom (MvPolynomial.X j)
    (t : LaurentPolynomial Γ(X, W.1)) = LaurentPolynomial.T 1 := by
  change ((MvPolynomial.eval₂Hom _ _ (MvPolynomial.X j) :
    extendedReesAlgebra (I.ideal ⟨W.1, W.2⟩)) : LaurentPolynomial Γ(X, W.1)) = _
  rw [MvPolynomial.eval₂Hom_X']

end HodgeAtoms

module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.derivedInverseImage
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.derivedInverseImage
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.derivedMapClassPullback.sheafRepresentative

public section
open CategoryTheory AlgebraicGeometry TopologicalSpace
open Scheme.Modules (pullback)
open TauCeti.AlgebraicGeometry.Scheme.Modules (Cohomology cohomologyFunctor)
namespace HodgeAtoms
universe u
attribute [local instance] HasDerivedCategory.standard

/-- Pullback of a cohomology class computed on its single-degree representative. -/
theorem cohomologyPullback_ext_hom {P P' : Scheme.{u}} (h : P' ⟶ P) {T : P.Modules}
    {T' : P'.Modules} (θ : (pullback h).obj T ≅ T') (n : ℕ) (c : Cohomology T n)
    (y : (DerivedCategory.singleFunctor _ 0).obj
        ((constantSheaf (Opens.grothendieckTopology P) AddCommGrpCat.{u}).obj
          (AddCommGrpCat.of (ULift.{u} ℤ))) ⟶
      (DerivedCategory.singleFunctor _ (-(n : ℤ))).obj ((SheafOfModules.toSheaf P.ringCatSheaf).obj T))
    (hy : y ≫ ((DerivedCategory.singleFunctors _).shiftIso (n : ℤ) (-(n : ℤ)) 0
      (add_neg_cancel _)).inv.app ((SheafOfModules.toSheaf P.ringCatSheaf).obj T) =
        Abelian.Ext.hom c) :
  let FP : P.Modules ⥤ Sheaf (Opens.grothendieckTopology P) AddCommGrpCat.{u} :=
    SheafOfModules.toSheaf P.ringCatSheaf
  let FP' : P'.Modules ⥤ Sheaf (Opens.grothendieckTopology P') AddCommGrpCat.{u} :=
    SheafOfModules.toSheaf P'.ringCatSheaf
  let ZP := (constantSheaf (Opens.grothendieckTopology P) AddCommGrpCat.{u}).obj
    (AddCommGrpCat.of (ULift.{u} ℤ))
  let TP := FP.obj T
  let TP' := FP'.obj T'
  let F := derivedInverseImage h
  let pb := (Opens.map h.base).sheafPullback AddCommGrpCat.{u}
    (Opens.grothendieckTopology P) (Opens.grothendieckTopology P')
  let c0 := ((Opens.map h.base).sheafPullbackConstantSheafIso AddCommGrpCat.{u}
    (Opens.grothendieckTopology P) (Opens.grothendieckTopology P')
    (AddCommGrpCat.of (ULift.{u} ℤ))).inv
  let compθ : pb.obj (FP.obj T) ⟶ FP'.obj T' :=
    (_root_.AlgebraicGeometry.Scheme.Hom.toSheafPullbackComparison h).app T ≫ FP'.map θ.hom
  let SP'0 := DerivedCategory.singleFunctor (Sheaf (Opens.grothendieckTopology P') AddCommGrpCat.{u}) 0
  let SP'm := DerivedCategory.singleFunctor (Sheaf (Opens.grothendieckTopology P') AddCommGrpCat.{u}) (-(n : ℤ))
  let shP' := ((DerivedCategory.singleFunctors (Sheaf (Opens.grothendieckTopology P') AddCommGrpCat.{u})).shiftIso
    (n : ℤ) (-(n : ℤ)) 0 (add_neg_cancel _))
  Abelian.Ext.hom ((cohomologyFunctor P' n).map θ.hom (h.cohomologyPullback T n c)) =
    SP'0.map c0 ≫ (derivedInverseImageSingle h 0).inv.app ZP ≫ F.map y ≫
      (derivedInverseImageSingle h (-(n : ℤ))).hom.app TP ≫ SP'm.map compθ ≫ shP'.inv.app TP' := by
  dsimp only
  rw [Scheme.Hom.cohomologyPullback_def]
  unfold derivedInverseImageSingle derivedInverseImage
  exact sheafPullback_singleRepresentative
    ((Opens.map h.base).sheafPullback AddCommGrpCat.{u}
      (Opens.grothendieckTopology P) (Opens.grothendieckTopology P'))
    ((Opens.map h.base).sheafPullbackConstantSheafIso AddCommGrpCat.{u}
      (Opens.grothendieckTopology P) (Opens.grothendieckTopology P')
      (AddCommGrpCat.of (ULift.{u} ℤ))).inv
    ((Scheme.Hom.toSheafPullbackComparison h).app T)
    ((SheafOfModules.toSheaf P'.ringCatSheaf).map θ.hom) c y hy

end HodgeAtoms

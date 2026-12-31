module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.chartCotangentChange
public noncomputable section
open CategoryTheory AlgebraicGeometry Opposite Limits Bicategory
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack.CotangentLocal

/- The composition cell of represented stacks, written as in the normal-sheaf local model. -/
set_option quotPrecheck false in
local notation "mapComp" =>
  (fun {V W Y : Scheme.{0}} (f : V ⟶ W) (g : W ⟶ Y) =>
    (eqToIso (congrArg (HodgeAtoms.Stack.ofPresheafHom) (yoneda.map_comp f g)) ≪≫
      CategoryTheory.Pseudofunctor.ofPresheafMapComp (yoneda.map f) (yoneda.map g) :
      (show (schemeStack V).toSchPseudofunctor ⟶ (schemeStack Y).toSchPseudofunctor
        from HodgeAtoms.schemeStackMap (f ≫ g)) ≅
        HodgeAtoms.schemeStackMap f ≫ HodgeAtoms.schemeStackMap g))

set_option backward.isDefEq.respectTransparency false in
/-- The étale cotangent isomorphisms commute with a chart change. -/
theorem normalChartEtaleCotangentIso_change_assoc {X S : StackInGroupoids.{0}} {p : StackInGroupoids.Hom X S}
    (hX : IsDeligneMumford X) (hS : IsAlgebraicStack S) (A : RelativeDmCotangentPresentation p) (u v : RelativeConeEmbeddingChart p)
    (kc : NormalSheafChartChange p mapComp v u)
    (hU : IsDeligneMumford (schemeStack u.U)) (hV : IsDeligneMumford (schemeStack v.U))
    (U : RelativeDmCotangentPresentation (u.toSource.vcomp p))
    (V : RelativeDmCotangentPresentation (v.toSource.vcomp p))
    [locX : HasDerivedCategory.{1} (SheafOfModules.{1} (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)))]
    [locU : HasDerivedCategory.{1} (SheafOfModules.{1}
      (ringCatSheaf (structureSheafCommRing (schemeStack u.U).toSchPseudofunctor)))]
    [locV : HasDerivedCategory.{1} (SheafOfModules.{1}
      (ringCatSheaf (structureSheafCommRing (schemeStack v.U).toSchPseudofunctor)))] :
    let f : (schemeStack v.U).toSchPseudofunctor ⟶ (schemeStack u.U).toSchPseudofunctor := schemeStackMap kc.ambient.chartMap
    let e : f ≫ (u.toSource.vcomp p) ≅ (v.toSource.vcomp p) ≫ (𝟙 S.toSchPseudofunctor) :=
      (Bicategory.associator (a := (schemeStack v.U).toSchPseudofunctor) (b := (schemeStack u.U).toSchPseudofunctor) (c := X.toSchPseudofunctor) (d := S.toSchPseudofunctor) f u.toSource p).symm ≪≫ (whiskerRightIso kc.sourceCell.symm p) ≪≫
        (Bicategory.rightUnitor (a := (schemeStack v.U).toSchPseudofunctor) (b := S.toSchPseudofunctor) (v.toSource.vcomp p)).symm
    let δU := (RelativeDmCotangentDescent hU hV hS hS (u.toSource.vcomp p)
      (v.toSource.vcomp p) f (𝟙 S.toSchPseudofunctor) e U V).val

    let γ := dmEtaleDerivedTwoMorphism hX hV kc.sourceCell ≪≫
      dmDerivedPullbackCompIso u.toSource f hX hU hV
    γ.hom.app (A.cotangentObject hX hS) ≫
      (dmStackDerivedPullback f hU hV).map (normalChartEtaleCotangentIso hX hS u hU A U).hom ≫
      δU = (normalChartEtaleCotangentIso hX hS v hV A V).hom := by
  intro f e δU γ
  exact (Category.assoc
    ((dmEtaleDerivedTwoMorphism hX hV kc.sourceCell).hom.app (A.cotangentObject hX hS))
    ((dmDerivedPullbackCompIso u.toSource f hX hU hV).hom.app (A.cotangentObject hX hS))
    ((dmStackDerivedPullback f hU hV).map (normalChartEtaleCotangentIso hX hS u hU A U).hom ≫ δU)).trans
    (normalChartEtaleCotangentIso_change hX hS A u v kc hU hV U V)
end HodgeAtoms.Stack.CotangentLocal

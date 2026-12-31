module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_cotangent_maps_public.normalChartSliceModules
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.chartOverChange
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.chartOverPushforward
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.chartOverScalars

open TauCeti.SheafOfModules (ringCatSheaf)
public noncomputable section
open CategoryTheory AlgebraicGeometry Opposite
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack.CotangentLocal

universe u

set_option backward.isDefEq.respectTransparency false in
/-- Transport to the small étale site of the second chart commutes with
restriction to that chart. On sections the comparison uses the site
isomorphism acting identically on spaces. -/
theorem chartOver_modules {X : StackInGroupoids.{u}} (hX : IsDeligneMumford X)
    {U V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor} (g : V ⟶ U)
    (h : IsRepresentableWith (HoldsViaSome @Etale) (Pseudofunctor.ofPresheafMap g.φ.hom)) :
    let Z : AlgebraicSpaceEtaleObject (ofAlgSpace U.V).toSchPseudofunctor :=
      ⟨V.V, Pseudofunctor.ofPresheafMap g.φ.hom, h⟩
    let L := sliceChartFunctor hX V ⋙ Over.map g
    let R := sliceChartFunctor (algebraicSpace_isDeligneMumford U.V) Z ⋙
      Over.forget Z ⋙ sliceChartFunctor hX U
    let hU := algebraicSpace_isDeligneMumford U.V
    let RX := ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)
    let RU := ringCatSheaf (structureSheafCommRing (ofAlgSpace U.V).toSchPseudofunctor)
    let T := normalChartSliceModules hX U
    let S := normalChartSliceModules hX V
    let W := normalChartSliceModules hU Z
    ∃ (e : L ≅ R) (a : T ⋙ SheafOfModules.overFunctor RU Z ⋙ W ≅ SheafOfModules.overMap RX g ⋙ S),
      (∀ Q, EtaleSiteHom.φ (e.hom.app Q).left = 𝟙 Q.V) ∧
      ∀ M Q (x : M.val.obj (op (R.obj Q))),
        ((a.hom.app M).val.app (op Q)) x = M.val.map (e.hom.app Q).op x := by
  intro Z L R hU RX RU T S W
  obtain ⟨e, he⟩ := chartOver_change hX g h
  let K := etaleTopology (ofAlgSpace U.V).toSchPseudofunctor
  let I := etaleTopology (ofAlgSpace V.V).toSchPseudofunctor
  let RV := ringCatSheaf (structureSheafCommRing (ofAlgSpace V.V).toSchPseudofunctor)
  let := sliceChartDense hX U
  let := sliceChartDense hX V
  let := sliceChartDense hU Z
  let p := (sheafCompose K (forget₂ CommRingCat RingCat.{u+1})).map
    (normalChartSliceStructureIso hX U).inv
  let q := (sheafCompose I (forget₂ CommRingCat RingCat.{u+1})).map
    (normalChartSliceStructureIso hX V).inv
  let r := (sheafCompose I (forget₂ CommRingCat RingCat.{u+1})).map
    (normalChartSliceStructureIso hU Z).inv
  obtain ⟨a, ha⟩ := chartOver_pushforward g Z RX RU RV
    (sliceChartFunctor hX U) (sliceChartFunctor hX V) (sliceChartFunctor hU Z)
    p q r e (fun Q => chartOver_scalars hX g h e Q (he Q))
  exact ⟨e, a, he, ha⟩

end HodgeAtoms.Stack.CotangentLocal

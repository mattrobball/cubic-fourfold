module

public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.chart_criterion.top_points
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.chart_criterion.evaluated_section

public section

set_option autoImplicit false
set_option cleanup.letToHave false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite MonoidalCategory MonoidalClosed
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open CategoryTheory.Bicategory HodgeAtoms.SchemeEtaleZariski
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false in
/-- Matching chart points on every flat test at which each conormal section of the
module model evaluates against a dual point to its value on the normal cone. -/
theorem chartTopScalar {Base : Scheme.{0}}
    (F : Pseudofunctor (LocallyDiscrete (Over Base)ᵒᵖ) Cat.{0, 1})
    (hF : ∀ T : (Over Base)ᵒᵖ, IsGroupoid (F.obj ⟨T⟩))
    (hStk : F.IsStack (Scheme.fppfTopology.over Base))
    (site : @StackBigFlatSite Base F (fun T => hF (op T)))
    (hX : IsDeligneMumford (StackOver.ofSlice F hF hStk).X)
    {S : StackInGroupoids.{0}}
    {p : (StackOver.ofSlice F hF hStk).X.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
    (chart : RelativeConeEmbeddingChart p) :
    letI := chart.isClosedImmersion
    let N := chart.i.conormal
    let X := (StackOver.ofSlice F hF hStk).X.toSchPseudofunctor
    let J := etaleTopology X
    let R := structureSheafCommRing X
    let O := site.structureSheafAsSmall.{0,1,1}
    let K := (AsSmall.down : AsSmall.{1} F.CoGrothendieck ⥤ _).inducedTopology site.siteTopology
    let Z := normalSheafChartEtaleObject chart
    let qb := schemeChartToBigFlat F ⋙ (AsSmall.up : F.CoGrothendieck ⥤ AsSmall.{1} F.CoGrothendieck)
    let q := qb.obj Z
    let A := inducedFunctor (fun a : SchemeChartEtaleObjectData X => a.object)
    let real := flatSlice_vectorModuleRealization F site q
    ∀ (v : Sheaf.RingedToposMorphism R O)
      (d : v.geometric.R ⋙ sheafToPresheaf J (Type 1) ⋙ (Functor.whiskeringLeft _ _ _).obj A.op ≅
        sheafToPresheaf K (Type 1) ⋙ (Functor.whiskeringLeft _ _ _).obj qb.op)
      (rEt : Sheaf.RingedToposMorphism R (R.over Z.object))
      (rFl : Sheaf.RingedToposMorphism O (O.over q))
      (vU : Sheaf.RingedToposMorphism (R.over Z.object) (O.over q))
      (square : Sheaf.RingedToposMorphism.Iso
        (Sheaf.RingedToposMorphism.comp rEt vU) (Sheaf.RingedToposMorphism.comp v rFl))
      (eEt : rEt.geometric.L ≅ J.overPullback (Type 1) Z.object)
      (eFl : rFl.geometric.L ≅ K.overPullback (Type 1) q)
      (sameScheme : (AsSmall.down.obj q).base.left = chart.U),
    let toFlat : QuasicoherentSheaf chart.U ⥤ SheafOfModules.{1} (ringCatSheaf (O.over q)) :=
      sameScheme ▸ real.choose_spec.choose
    letI := TauCeti.SheafOfModules.monoidalClosed (O.over q)
    let E := (normalChartSliceModules hX Z.object).obj
      ((Sheaf.moduleDirectImage.{1} vU).obj (toFlat.obj N))
    ∀ (model : uliftModulePresheaf.{1} chart.U.ringCatSheaf.obj N.obj.val ≅
      schemeEtaleZariskiModulePresheaf chart.U E),
    isChartFlatModuleModel F hF hStk site hX chart N v d rEt rFl vU square eEt eFl sameScheme
      (toFlat.obj N) rfl model →
    let chartSite := sliceChartFunctor hX Z.object
    let U := chart.U
    let Y := (schemeStack U).toSchPseudofunctor
    let trivialChart := ((schemeEtaleComparisonFunctor U).obj (Scheme.Etale.mk (𝟙 U))).object
    let opensSite := zariskiRestrictionSiteFunctor Y U trivialChart.v trivialChart.isEtale
    let opens : U.Opens ≌ AsSmall.{1} U.Opens := AsSmall.equiv
    let eps := etaleZariskiRingedToposMorphism U
    let uD := eqToIso (Sheaf.moduleDirectImage_comp_underlying eps)
    let W : U.Opens := ⊤
    let B := chartSite.obj (opensSite.obj W)
    ∃ P : (v.geometric.L.obj ((presheafToSheaf J (Type 1)).obj (yoneda.obj Z.object))).obj.obj (op q),
      (geometricChartComparison A qb v.geometric d Z).hom.app (op q) P =
        ((sheafificationAdjunction K (Type 1)).unit.app (yoneda.obj q)).app (op q) (𝟙 q) ∧
      ∀ V' : Over q, ∃
        (pt : (v.geometric.L.obj ((presheafToSheaf J (Type 1)).obj (yoneda.obj B.left))).obj.obj (op V'.left))
        (t : (vU.geometric.L.obj ((presheafToSheaf (J.over Z.object) (Type 1)).obj
          (yoneda.obj B))).obj.obj (op V')),
        (v.geometric.L.map ((presheafToSheaf J (Type 1)).map (yoneda.map B.hom))).hom.app (op V'.left) pt =
          (v.geometric.L.obj ((presheafToSheaf J (Type 1)).obj (yoneda.obj Z.object))).obj.map V'.hom.op P ∧
        ChartPointsMatch Z.object q R O v rEt rFl vU square eEt eFl (B := B) (W := V') pt t ∧
        ∀ (s : N.obj.val.obj (op W)) (A' : Over q) (κ : V' ⟶ A')
          (T : Scheme.{0}) (hT : (AsSmall.down.obj A'.left).base.left = T) (u : T ⟶ chart.U)
          (ν : Over.mk u ⟶ Over.mk chart.i.normalConeToBase)
          (j : Over.mk chart.i.normalConeToBase ⟶
            ((relativeSpecSymmetricAlgebraAddGrp chart.U).obj (op N)).X)
          (_ : let ν' : Over.mk u ⟶ (MorphismProperty.Over.forget _ _ chart.U).obj chart.i.normalConeOver := ν
            relativeSpecSymmetricAlgebraPullbackHomEquiv N (Over.mk u) (ν ≫ j) =
              ((Scheme.Modules.pullbackPushforwardAdjunction u).homEquiv
                N.obj (𝟙_ T.Modules)).symm
                  (relativeSpecSymmetricAlgebraHomAddEquiv N (Over.mk u)
                    (ν' ≫ (MorphismProperty.Over.forget _ _ chart.U).map chart.i.normalConeToNormalSheafOver)))
          (g : (normalSheafChartTests F q sameScheme).obj V' ⟶ Over.mk u)
          (_ : g.left = (AsSmall.down.map κ.left).base.left ≫ eqToHom hT)
          (ξ : (SheafOfModules.dual (toFlat.obj N)).val.obj (op V'))
          (_ : isChartFlatDualPoint F site q sameScheme N V' (g ≫ ν ≫ j) ξ)
          (hΓ : O.obj.obj (op A'.left) = CommRingCat.of (ULift.{1} (Scheme.Γ.obj (op T)))),
          let x := (model.hom.app (op W)) (ULift.up s)
          let xs := (uD.hom.app E).hom.app (op (opens.functor.obj W)) x
          evaluateSheafDualSection (O.over q) (toFlat.obj N) V'
            (evaluateDirectImageSection
              (F := ((SheafOfModules.toSheaf (ringCatSheaf (O.over q))) ⋙
                sheafCompose (K.over q) (forget AddCommGrpCat.{1})).obj (toFlat.obj N))
              vU.geometric t xs) ξ =
          (ringCatSheaf O).obj.map κ.left.op (show (ringCatSheaf O).obj.obj (op A'.left) from
            (eqToHom hΓ.symm : CommRingCat.of (ULift.{1} (Scheme.Γ.obj (op T))) ⟶ _)
              (ULift.up (normalConeSectionValue chart.i (Over.mk u) ν s))) := by
  refine fun v d rEt rFl vU square eEt eFl sameScheme model hmodel => ?_
  refine (chartTopPointsMatch F hF hStk site hX chart
    (letI := chart.isClosedImmersion; chart.i.conormal) v d rEt rFl vU square eEt eFl
    sameScheme _ rfl model hmodel).elim fun V h₁ => h₁.elim fun rel h₂ => h₂.elim fun oi h₃ =>
      h₃.elim fun range h₄ => h₄.2.elim fun P hP => ?_
  refine ⟨P, hP.1, fun V' => (hP.2 V').elim fun f hf => hf.elim fun pt hpt => ?_⟩
  refine ⟨pt, _, hpt.1, hpt.2, ?_⟩
  intro s A' κ T hT u ν j hj g hg ξ hξ hΓ
  have value := @chartFlatModuleSection_normalCone_value Base chart.U F (fun T => hF (op T)) site _
    sameScheme _ chart.i chart.isClosedImmersion _ _ _ _ _ vU _ V V' f rel oi range s _ (h₄.1 s)
  exact value A' κ T hT u ν j hj g hg ξ hξ hΓ

end HodgeAtoms.Stack

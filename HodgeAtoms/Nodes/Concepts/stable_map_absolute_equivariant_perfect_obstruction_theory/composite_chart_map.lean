module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.smooth_atlas_lift_public.IsSmoothAtlasLift
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_presentation_map
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.composite_cancel
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.composite_cell.api
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.composite_lift
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.composite_paste.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.is_representable_with_of_iso

public noncomputable section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack

universe u
set_option backward.isDefEq.respectTransparency false

variable {X B S : StackInGroupoids.{u}}
  {g : StackInGroupoids.Hom X B} {h : StackInGroupoids.Hom B S}
  (pG : RelativeDmCotangentPresentation g)
  (pF : RelativeDmCotangentPresentation (g.vcomp h))
  (P : RelativeDmCotangentPresentationMap (X := X) (S := S) (X' := X) (S' := B)
    pF pG (𝟙 X.toSchPseudofunctor) h
    (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) (g.vcomp h)))



theorem presentationMap_sourceMap_isRepresentableSmooth
    (hlift : IsSmoothAtlasLift h pF.base pG.base P.baseMap P.baseComm) :
    IsRepresentableWith (HoldsViaSome @Smooth) (ofPresheafHom (yoneda.map P.sourceMap)) := by
  let k := ofPresheafHom (yoneda.map P.sourceMap)
  let l := ofPresheafHom (yoneda.map P.baseMap)
  let p := ofPresheafHom (yoneda.map pF.chartMap)
  let q := ofPresheafHom (yoneda.map pG.chartMap)
  let z := TauCeti.Stack.twoFiberProduct.lift.{u+1,u} g pG.base.map pG.source.map q pG.chartComm.symm
  let u₀ := TauCeti.Stack.twoFiberProduct.lift.{u+1,u} (g ≫ h) pF.base.map pF.source.map p
    pF.chartComm.symm
  have hz : IsRepresentableWith (HoldsViaSome @Etale) z := by
    obtain ⟨r, ex, es, he, hr, _⟩ := pG.etaleCover
    exact representableWith_comparisonLift _ _ _ _ _ r ex es he hr
  have hu : IsRepresentableWith (HoldsViaSome @Etale) u₀ := by
    obtain ⟨r, ex, es, he, hr, _⟩ := pF.etaleCover
    exact representableWith_comparisonLift _ _ _ _ _ r ex es he hr
  refine representableSmooth_of_etale_chart_composite u₀ P.sourceMap hu ?_
  have hl := canonicalLift_of_atlasComparison h pF.base pG.base P.baseMap P.baseComm hlift
  have sm := smoothAtlasComparison_paste g h pF.base.map pG.base.map l P.baseComm z
    pG.source.isSmooth.2.1 hz hl
  let chartCell : yoneda.map pG.chartMap ≫ yoneda.map P.baseMap =
      yoneda.map P.sourceMap ≫ yoneda.map pF.chartMap := by
    simp only [← CategoryTheory.Functor.map_comp, P.chartsComm]
  let d : q ≫ l ≅ k ≫ p :=
    (Pseudofunctor.ofPresheafMapComp (yoneda.map pG.chartMap) (yoneda.map P.baseMap)).symm ≪≫
      eqToIso (congrArg (fun s => ofPresheafHom s) chartCell) ≪≫
        Pseudofunctor.ofPresheafMapComp (yoneda.map P.sourceMap) (yoneda.map pF.chartMap)
  suffices hc : ∀ (W : LocallyDiscrete Scheme.{u}ᵒᵖ)
      (v : (schemeStack pG.source.U).toSchPseudofunctor.obj W),
      (h.app W).toFunctor.map ((g.app W).toFunctor.map ((P.sourceComm.hom.as.app W).toNatTrans.app v)) ≫
        (h.app W).toFunctor.map ((pG.chartComm.inv.as.app W).toNatTrans.app v) ≫
        (P.baseComm.inv.as.app W).toNatTrans.app ((q.app W).toFunctor.obj v) ≫
        (pF.base.map.app W).toFunctor.map ((d.hom.as.app W).toNatTrans.app v) =
        (pF.chartComm.inv.as.app W).toNatTrans.app ((k.app W).toFunctor.obj v) by
    obtain ⟨e⟩ := chartComparison_iso_of_pointwise g h pF.base.map pG.base.map
      pF.source.map pG.source.map p q k l pF.chartComm pG.chartComm P.sourceComm P.baseComm d hc
    exact isRepresentableWith_of_iso e sm
  intro W v
  have hw := congrArg (fun t => (t.hom.as.app W).toNatTrans.app v) P.coherent
  change ((((h.app W).toFunctor.map ((g.app W).toFunctor.map
      ((P.sourceComm.hom.as.app W).toNatTrans.app v)) ≫ ((𝟙 _ ≫ 𝟙 _) ≫ 𝟙 _)) ≫
      (h.app W).toFunctor.map ((pG.chartComm.inv.as.app W).toNatTrans.app v)) ≫
      ((𝟙 _ ≫ (P.baseComm.inv.as.app W).toNatTrans.app ((q.app W).toFunctor.obj v)) ≫ 𝟙 _)) ≫
      (pF.base.map.app W).toFunctor.map ((d.hom.as.app W).toNatTrans.app v) =
    (𝟙 _ ≫ (pF.chartComm.inv.as.app W).toNatTrans.app ((k.app W).toFunctor.obj v)) ≫ 𝟙 _ at hw
  simpa only [Category.comp_id, Category.id_comp, Category.assoc] using hw

end HodgeAtoms.Stack

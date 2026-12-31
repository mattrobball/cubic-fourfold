module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.chartFibreEquivalence_of_chosen
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_cotangent_model
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.big_flat_to_small_etale_ringed_topos_choice
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_flat_conormal_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.triangle
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_conormal_ends_public.normalChartEtaleModule
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.model
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.etale_zariski_qc_counit_is_iso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.zariski_arrow
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.module_maps.model.natural
public section
open HodgeAtoms.SchemeEtaleZariski
open CategoryTheory.Pretriangulated
open CategoryTheory Limits AlgebraicGeometry Opposite
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack.CotangentLocal

attribute [-instance] smallSheafModuleDerivedCategory_dm_derived_base_change_comparison in
attribute [-instance] CategoryTheory.GrothendieckTopology.wEqualsLocallyBijective_type_max in
set_option cleanup.letToHave false in
set_option backward.isDefEq.respectTransparency false in
theorem chartFlatModuleModel_natural {Base : Scheme.{0}}
    (F : Pseudofunctor (LocallyDiscrete (Over Base)ᵒᵖ) Cat.{0, 1})
    (hF : ∀ T : (Over Base)ᵒᵖ, IsGroupoid (F.obj ⟨T⟩))
    (hStk : F.IsStack (Scheme.fppfTopology.over Base))
    (site : @StackBigFlatSite Base F (fun T => hF (op T)))
    (hX : IsDeligneMumford (StackOver.ofSlice F hF hStk).X)
    {S : StackInGroupoids.{0}}
    {p : (StackOver.ofSlice F hF hStk).X.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
    (chart : RelativeConeEmbeddingChart p)
    :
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
    let v : Sheaf.RingedToposMorphism R O := bigFlatToSmallEtaleRingedTopos F hF hStk site hX
    let d : v.geometric.R ⋙ sheafToPresheaf J (Type 1) ⋙ (Functor.whiskeringLeft _ _ _).obj A.op ≅
        sheafToPresheaf K (Type 1) ⋙ (Functor.whiskeringLeft _ _ _).obj qb.op :=
      (bigFlatToSmallEtaleRingedTopos_spec F hF hStk site hX).choose
    ∀ (dat : ChartSliceData R O v Z.object q (geometricChartComparison A qb v.geometric d Z)),
    let vU := dat.vA
    ∀ (sameScheme : (AsSmall.down.obj q).base.left = chart.U),
    let toFlat : QuasicoherentSheaf chart.U ⥤ SheafOfModules.{1} (ringCatSheaf (O.over q)) :=
      sameScheme ▸ real.choose_spec.choose
    let E : QuasicoherentSheaf chart.U ⥤ SheafOfModules.{1}
      (ringCatSheaf (structureSheafCommRing (schemeStack chart.U).toSchPseudofunctor)) :=
      toFlat ⋙ Sheaf.moduleDirectImage vU ⋙ normalChartSliceModules hX Z.object
    ∀ (r : ∀ N : QuasicoherentSheaf chart.U, uliftModulePresheaf.{1} chart.U.ringCatSheaf.obj N.obj.val ≅
      schemeEtaleZariskiModulePresheaf chart.U (E.obj N)),
    (∀ N, isChartFlatModuleModel F hF hStk site hX chart N v d dat.rEt dat.rFl vU dat.square
        dat.eEt dat.eFl sameScheme (toFlat.obj N) rfl (r N)) →
    IsNaturalZariskiModel chart.U E r := by
  exact fun dat sameScheme r hr =>
    chartFlatModuleModel_natural_of_eq F hF hStk site hX chart dat sameScheme _ rfl r hr

end HodgeAtoms.Stack.CotangentLocal

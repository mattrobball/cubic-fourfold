module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.normalized_etale.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.chartDifferentialFixed
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.model
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.normalized_triangle
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.etale_arrow
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.normalized_descent
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.module_natural
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.etale_qc
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.smooth_normalized
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.closed_normalized
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.zariski_arrow
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.conormal_differential_choose_law
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_flat_conormal_comparison
public section
open HodgeAtoms.SchemeEtaleZariski
open CategoryTheory.Pretriangulated
open CategoryTheory Limits AlgebraicGeometry Opposite
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Pseudofunctor.StrongTrans
open HodgeAtoms.Stack.CotangentLocal
namespace HodgeAtoms.Stack
attribute [-instance] smallSheafModuleDerivedCategory_dm_derived_base_change_comparison in
attribute [-instance] CategoryTheory.GrothendieckTopology.wEqualsLocallyBijective_type_max in
set_option cleanup.letToHave false in
set_option backward.isDefEq.respectTransparency false in
/-- A natural realization on the étale slice gives the comparison for the
fixed coefficient identifications. -/
theorem chartNormalized_slice {X S : StackInGroupoids.{0}}
    {p : X.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
    (hX : IsDeligneMumford X)
    (hS : IsAlgebraicStack S) (A : RelativeDmCotangentPresentation p)
    (a : SmoothAtlas S.toSchPseudofunctor) (chart : RelativeConeEmbeddingChart p)
    [locX : HasDerivedCategory.{1} (SheafOfModules.{1} (ringCatSheaf
      (structureSheafCommRing X.toSchPseudofunctor)))]
    :
    letI := chart.isClosedImmersion
    let R := structureSheafCommRing X.toSchPseudofunctor
    let Z := normalSheafChartEtaleObject chart
    let E := SheafOfModules.{1} (ringCatSheaf (R.over Z.object))
    ∀ [loc : HasDerivedCategory.{1} E],
    let hP := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj chart.P)
    let hChart := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj chart.U)
    let RP := ringCatSheaf (structureSheafCommRing (schemeStack chart.P).toSchPseudofunctor)
    let locP : HasDerivedCategory.{1} (SheafOfModules.{1} RP) :=
      letI := derivedSheafLocallySmall RP
      MorphismProperty.hasLocalizationOfLocallySmall
        (HomologicalComplex.quasiIso _ (ComplexShape.up ℤ))
        (@DerivedCategory.Q _ _ _ (HasDerivedCategory.standard (SheafOfModules.{1} RP)))
    let presentation := RelativeDmCotangentPresentation.ofSmoothAtlas (f := chart.toTarget) hP hS a
    let chartPresentation :=
      RelativeDmCotangentPresentation.ofSmoothAtlas (f := chart.toSource.vcomp p) hChart hS a
    let omegaModel := @smoothSchemeCotangentDegreeZero S hS chart.P chart.toTarget hP chart.smooth
      (hS.diagonal chart.P chart.toTarget) a locP
    let Ω := omegaModel.choose
    ∀ (hG : ((Scheme.Modules.pullback chart.i).obj Ω).IsQuasicoherent)
      (dQC : chart.i.conormal ⟶ (⟨_, hG⟩ : QuasicoherentSheaf chart.U)),
      IsChartCotangentDifferential hS a chart ((Scheme.Modules.pullback chart.i).obj Ω) dQC.hom →
    let G : QuasicoherentSheaf chart.U := ⟨_, hG⟩
    ∀ {C : Type 2} [Category.{1} C] (T₀ : QuasicoherentSheaf chart.U ⥤ C) (D : C ⥤ E),
    let T : QuasicoherentSheaf chart.U ⥤ SheafOfModules.{1}
        (ringCatSheaf (structureSheafCommRing (schemeStack chart.U).toSchPseudofunctor)) :=
      T₀ ⋙ D ⋙ normalChartSliceModules hX Z.object
    let Model := fun L : QuasicoherentSheaf chart.U =>
      uliftModulePresheaf.{1} chart.U.ringCatSheaf.obj L.obj.val ≅ schemeEtaleZariskiModulePresheaf chart.U ((normalChartSliceModules hX Z.object).obj (D.obj (T₀.obj L)))
    ∀ (fixes : ∀ L, Model L → Prop) (ρ : ∀ L, Model L), (∀ L, fixes L (ρ L)) →
      IsNaturalZariskiModel chart.U T ρ → (∀ L, (T.obj L).IsQuasicoherent) →
    let conormalIso : (Scheme.Modules.pullback chart.i).obj chart.i.ker.sheaf ≅ (@Scheme.Hom.conormal _ _ chart.i (@IsImmersion.instOfIsClosedImmersion _ _ _ chart.isClosedImmersion)).obj :=
      letI := chart.isClosedImmersion
      chart.i.conormalObjIsoPullbackKer.symm
    let conormalLift : uliftModulePresheaf.{1} chart.U.ringCatSheaf.obj
          ((Scheme.Modules.pullback chart.i).obj chart.i.ker.sheaf).val ⟶
        uliftModulePresheaf.{1} chart.U.ringCatSheaf.obj chart.i.conormal.obj.val :=
      PresheafOfModules.homMk
        (Functor.whiskerRight ((PresheafOfModules.toPresheaf _).map conormalIso.hom.val)
          AddCommGrpCat.uliftFunctor.{1, 0})
        (fun A r m => congrArg ULift.up ((conormalIso.hom.val.app A).hom.map_smul r m.down))
    ∃ μ : normalChartConormalHom Z.object R (A.cotangentObject hX hS) (D.map (T₀.map dQC)),
      @normalChartConormalComparison X S p hX hS A chart presentation chartPresentation
      locX locP Ω omegaModel.choose_spec.2.some loc _ _ (D.map (T₀.map dQC))
      (fun e => ∃ z, fixes chart.i.conormal z ∧ HEq e.hom (conormalLift ≫ z.hom))
      (fun e => ∃ z, fixes G z ∧ HEq e z) μ := by
  let := chart.isClosedImmersion
  intro R Z E loc hP hU RP locP P U omegaModel Ω hG dQC hd G C cat T₀ D T Model fixes ρ hρ hn hq conormalIso conormalLift
  let model := omegaModel.choose_spec.2.some
  let OU := ringCatSheaf (structureSheafCommRing (schemeStack chart.U).toSchPseudofunctor)
  let EU := SheafOfModules.{1} OU
  let := derivedSheafLocallySmall OU
  let locU : HasDerivedCategory.{1} EU := MorphismProperty.hasLocalizationOfLocallySmall
    (HomologicalComplex.quasiIso EU (ComplexShape.up ℤ))
    (@DerivedCategory.Q _ _ _ (HasDerivedCategory.standard EU))
  obtain ⟨m, ν, s, k, c, hm', hν, hs, hk, hco, htr⟩ :=
    @chartNormalized_etale_of_differential _ S p chart hS a locU hG dQC hd T ρ hn hq
  refine @normalChartConormalComparison_of_chart X S p hX hS A chart P U locX locP Ω model loc
    _ _ (D.map (T₀.map dQC)) (fun e => ∃ z, fixes chart.i.conormal z ∧ HEq e.hom (conormalLift ≫ z.hom))
    (fun e => ∃ z, fixes G z ∧ HEq e z) m (ρ G)
    ⟨ρ chart.i.conormal, hρ _, hm'⟩ ⟨ρ G, hρ _, HEq.rfl⟩ s k c ⟨ν, hν, hs⟩ hk hco htr

attribute [-instance] smallSheafModuleDerivedCategory_dm_derived_base_change_comparison in
attribute [-instance] CategoryTheory.GrothendieckTopology.wEqualsLocallyBijective_type_max in
set_option cleanup.letToHave false in
set_option backward.isDefEq.respectTransparency false in
/-- The chosen coefficient identifications for the flat slice are natural
and realize quasicoherent étale modules. -/
theorem chartFlat_models {Base : Scheme.{0}}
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
    ∃ (r : ∀ N : QuasicoherentSheaf chart.U, uliftModulePresheaf.{1} chart.U.ringCatSheaf.obj N.obj.val ≅
      schemeEtaleZariskiModulePresheaf chart.U ((normalChartSliceModules hX Z.object).obj ((Sheaf.moduleDirectImage vU).obj (toFlat.obj N)))),
    (∀ N, isChartFlatModuleModel F hF hStk site hX chart N v d dat.rEt dat.rFl vU dat.square
        dat.eEt dat.eFl sameScheme (toFlat.obj N) rfl (r N)) ∧
    IsNaturalZariskiModel chart.U E r ∧ ∀ N, (E.obj N).IsQuasicoherent := by
  intro X J R O K Z qb q A real v d dat vU sameScheme T₀ T
  let ρ := fun L => (exists_chartFlatModuleModel F hF hStk site hX chart L dat sameScheme (T₀.obj L) rfl).choose
  have hρ := fun L => (exists_chartFlatModuleModel F hF hStk site hX chart L dat sameScheme (T₀.obj L) rfl).choose_spec
  have hn := chartFlatModuleModel_natural F hF hStk site hX chart dat sameScheme ρ hρ
  have hq := chartFlatEtaleQuasicoherent F hF hStk site hX chart dat sameScheme T rfl
  exact ⟨ρ, hρ, hn, hq⟩


end HodgeAtoms.Stack

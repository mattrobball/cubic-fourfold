module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_flat_conormal_comparison
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_flat_conormal_comparison

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Bicategory CategoryTheory.Limits Opposite
open scoped Pseudofunctor.StrongTrans
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

set_option cleanup.letToHave false in
attribute [-instance] smallSheafModuleDerivedCategory_dm_derived_base_change_comparison in
/-- A normalized flat conormal comparison induces the étale comparison with
the same conormal coefficient identification. -/
theorem normalChartFlatConormalComparison.toEtale {Base : Scheme.{0}}
    (F : Pseudofunctor (LocallyDiscrete (Over Base)ᵒᵖ) Cat.{0, 1})
    (hF : ∀ T : (Over Base)ᵒᵖ, IsGroupoid (F.obj ⟨T⟩))
    (hStk : F.IsStack (Scheme.fppfTopology.over Base))
    (site : @StackBigFlatSite Base F (fun T => hF (op T)))
    (hX : IsDeligneMumford (StackOver.ofSlice F hF hStk).X)
    {S : StackInGroupoids.{0}}
    {p : (StackOver.ofSlice F hF hStk).X.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
    (hS : IsAlgebraicStack S)
    (A : RelativeDmCotangentPresentation p) (chart : RelativeConeEmbeddingChart p)
    (P : RelativeDmCotangentPresentation chart.toTarget)
    (U : RelativeDmCotangentPresentation (chart.toSource.vcomp p))
    [locX : HasDerivedCategory.{1} (SheafOfModules.{1} (ringCatSheaf
      (structureSheafCommRing (StackOver.ofSlice F hF hStk).X.toSchPseudofunctor)))]
    [locP : HasDerivedCategory.{1} (SheafOfModules.{1} (ringCatSheaf
      (structureSheafCommRing (schemeStack chart.P).toSchPseudofunctor)))]
    (Ω : chart.P.Modules)
    (omegaModel : uliftModulePresheaf.{1} chart.P.ringCatSheaf.obj Ω.val ≅
      schemeEtaleZariskiModulePresheaf chart.P
        ((DerivedCategory.homologyFunctor
          (SheafOfModules.{1} (ringCatSheaf (structureSheafCommRing
            (schemeStack chart.P).toSchPseudofunctor))) 0).obj
          (@RelativeDmCotangentPresentation.cotangentObject _ _ _
            (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj chart.P)) hS P locP))) :
    let X := (StackOver.ofSlice F hF hStk).X.toSchPseudofunctor
    let J := etaleTopology X
    let R := structureSheafCommRing X
    let O := site.structureSheafAsSmall.{0,1,1}
    let K := (AsSmall.down : AsSmall.{1} F.CoGrothendieck ⥤ _).inducedTopology site.siteTopology
    let Z := normalSheafChartEtaleObject chart
    let qb := schemeChartToBigFlat F ⋙ (AsSmall.up : F.CoGrothendieck ⥤ AsSmall.{1} F.CoGrothendieck)
    let q := qb.obj Z
    let SChart := inducedFunctor (fun b : SchemeChartEtaleObjectData X => b.object)
    let REAL := flatSlice_vectorModuleRealization F site q
    ∀ (v : Sheaf.RingedToposMorphism R O)
      (d : v.geometric.R ⋙ sheafToPresheaf J (Type 1) ⋙ (Functor.whiskeringLeft _ _ _).obj SChart.op ≅
        sheafToPresheaf K (Type 1) ⋙ (Functor.whiskeringLeft _ _ _).obj qb.op)
      (rEt : Sheaf.RingedToposMorphism R (R.over Z.object))
      (rFl : Sheaf.RingedToposMorphism O (O.over q))
      (vU : Sheaf.RingedToposMorphism (R.over Z.object) (O.over q))
      (square : Sheaf.RingedToposMorphism.Iso
        (Sheaf.RingedToposMorphism.comp rEt vU) (Sheaf.RingedToposMorphism.comp v rFl))
      (eEt : rEt.geometric.L ≅ J.overPullback (Type 1) Z.object)
      (eFl : rFl.geometric.L ≅ K.overPullback (Type 1) q)
      (sameScheme : (AsSmall.down.obj q).base.left = chart.U)
      (hM : ((@Scheme.Hom.conormal _ _ chart.i (@IsImmersion.instOfIsClosedImmersion _ _ _ chart.isClosedImmersion)).obj).IsQuasicoherent)
      (hG : ((Scheme.Modules.pullback chart.i).obj Ω).IsQuasicoherent),
    let M : QuasicoherentSheaf chart.U := ⟨_, hM⟩
    let G : QuasicoherentSheaf chart.U := ⟨_, hG⟩
    ∀ (dQC : M ⟶ G),
    let toFlat : QuasicoherentSheaf chart.U ⥤ SheafOfModules.{1} (ringCatSheaf (O.over q)) :=
      sameScheme ▸ REAL.choose_spec.choose
    let dEt := (Sheaf.moduleDirectImage.{1} vU).map (toFlat.map dQC)
    let E := SheafOfModules.{1} (ringCatSheaf (R.over Z.object))
    ∀ [locU : HasDerivedCategory.{1} E],
    let normalized := @normalChartFlatConormalComparison Base F hF hStk site hX S p hS A chart P U locX locP Ω omegaModel
      v d rEt rFl vU square eEt eFl sameScheme hM hG dQC locU
  let mFlat := toFlat.obj M
  let gFlat := toFlat.obj G
  let direct := Sheaf.moduleDirectImage.{1} vU
  let compare := @normalChartConormalComparison (StackOver.ofSlice F hF hStk).X S p
    hX hS A chart P U locX locP Ω omegaModel
    locU (direct.obj mFlat) (direct.obj gFlat) dEt
  let fixesM := isChartFlatModuleModel F hF hStk site hX chart M v d rEt rFl vU square eEt eFl
    sameScheme mFlat rfl
  -- The library conormal sheaf is compared with the pullback of the ideal sheaf.
  let conormalIso : (Scheme.Modules.pullback chart.i).obj chart.i.ker.sheaf ≅ (@Scheme.Hom.conormal _ _ chart.i (@IsImmersion.instOfIsClosedImmersion _ _ _ chart.isClosedImmersion)).obj :=
    let := chart.isClosedImmersion
    chart.i.conormalObjIsoPullbackKer.symm
  let conormalLift : uliftModulePresheaf.{1} chart.U.ringCatSheaf.obj
        ((Scheme.Modules.pullback chart.i).obj chart.i.ker.sheaf).val ⟶
      uliftModulePresheaf.{1} chart.U.ringCatSheaf.obj M.obj.val :=
    PresheafOfModules.homMk
      (Functor.whiskerRight ((PresheafOfModules.toPresheaf _).map conormalIso.hom.val)
        AddCommGrpCat.uliftFunctor.{1, 0})
      (fun A r m => congrArg ULift.up ((conormalIso.hom.val.app A).hom.map_smul r m.down))
  -- The same presheaf isomorphisms enter both presentations of the coefficient
  -- modules. Their types are expressed through different site functors.
  ∀ μ, normalized μ → ∃ μ' fixesG, compare
    (fun e => ∃ model, fixesM model ∧ HEq e.hom (conormalLift ≫ model.hom))
    fixesG μ' ∧ HEq μ μ' := by
  intro X J R O K Z qb q SChart REAL v d rEt rFl vU square eEt eFl sameScheme hM hG M G
    dQC toFlat dEt E locU normalized mFlat gFlat direct compare fixesM conormalIso conormalLift μ h
  let fixesG := isChartFlatModuleModel F hF hStk site hX chart G v d rEt rFl vU square eEt eFl
    sameScheme gFlat rfl
  let μ' : normalChartConormalHom Z.object R (A.cotangentObject hX hS) dEt := by
    with_reducible_and_instances exact μ
  have hμ : HEq μ μ' := by with_reducible_and_instances exact HEq.rfl
  refine ⟨μ', fun e => ∃ model, fixesG model ∧ HEq e model, ?_, ?_⟩
  · unfold normalized at h
    delta normalChartFlatConormalComparison at h
    with_reducible_and_instances exact h
  · exact hμ

end HodgeAtoms.Stack

module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.sections
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.big_flat_to_small_etale_ringed_topos_choice
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.normalized
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.equiv_add
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.equiv_smul
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.equiv_restrict
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.normalized_model.api

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite MonoidalCategory MonoidalClosed
open TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open CategoryTheory.Bicategory HodgeAtoms.SchemeEtaleZariski
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false in
theorem exists_presheafIso_of_normalized (U : Scheme.{0}) (N : QuasicoherentSheaf U)
    (T : PresheafOfModules.{1} U.ringCatSheaf.obj)
    (e : ∀ W : U.Opens, ULift.{1} (N.obj.val.obj (op W)) ≃ T.obj (op W))
    (ha : ∀ W x y, e W (x + y) = e W x + e W y)
    (hs : ∀ W (a : U.ringCatSheaf.obj.obj (op W)) x, e W (a • x) = a • e W x)
    (hr : ∀ {W W' : U.Opens} (i : W' ⟶ W) x,
      e W' ((uliftModulePresheaf.{1} U.ringCatSheaf.obj N.obj.val).map i.op x) =
        T.map i.op (e W x)) :
    ∃ model : uliftModulePresheaf.{1} U.ringCatSheaf.obj N.obj.val ≅ T,
      ∀ W x, model.hom.app (op W) x = e W x := by
  let L := uliftModulePresheaf.{1} U.ringCatSheaf.obj N.obj.val
  let lin (W : U.Opensᵒᵖ) : L.obj W ≃ₗ[U.ringCatSheaf.obj.obj W] T.obj W :=
    { toEquiv := e W.unop
      map_add' := ha W.unop
      map_smul' := hs W.unop }
  let model : L ≅ T := PresheafOfModules.isoMk (fun W => (lin W).toModuleIso) (by
    intro W W' i
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    exact hr i.unop)
  exact ⟨model, fun _ _ => rfl⟩

set_option cleanup.letToHave false in
set_option backward.isDefEq.respectTransparency false in
theorem exists_chartFlatModuleModel {Base : Scheme.{0}}
    (F : Pseudofunctor (LocallyDiscrete (Over Base)ᵒᵖ) Cat.{0, 1})
    (hF : ∀ T : (Over Base)ᵒᵖ, IsGroupoid (F.obj ⟨T⟩))
    (hStk : F.IsStack (Scheme.fppfTopology.over Base))
    (site : @StackBigFlatSite Base F (fun T => hF (op T)))
    (hX : IsDeligneMumford (StackOver.ofSlice F hF hStk).X)
    {S : StackInGroupoids.{0}}
    {p : (StackOver.ofSlice F hF hStk).X.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
    (chart : RelativeConeEmbeddingChart p)
    (N : QuasicoherentSheaf chart.U) :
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
    ∀ (flat : SheafOfModules.{1} (ringCatSheaf (O.over q))) (hFlat : flat = toFlat.obj N),
    let E := (normalChartSliceModules hX Z.object).obj ((Sheaf.moduleDirectImage.{1} vU).obj flat)
    ∃ model : uliftModulePresheaf.{1} chart.U.ringCatSheaf.obj N.obj.val ≅
        schemeEtaleZariskiModulePresheaf chart.U E,
      isChartFlatModuleModel F hF hStk site hX chart N v d dat.rEt dat.rFl vU dat.square
        dat.eEt dat.eFl sameScheme flat hFlat model := by
  refine fun dat sameScheme flat hFlat => ?_
  refine (exists_chartFlatEquiv F hF hStk site hX chart N _ (bigFlatToSmallEtaleRingedTopos_spec F hF hStk site hX).choose dat sameScheme flat hFlat).elim fun e he => ?_
  have ha := chartFlatEquiv_add F hF hStk site hX chart N dat sameScheme flat hFlat e he
  have hs := chartFlatEquiv_smul F hF hStk site hX chart N dat sameScheme flat hFlat e he
  have hr {W W' : chart.U.Opens} (i : W' ⟶ W) := chartFlatEquiv_restrict F hF hStk site hX chart N dat sameScheme flat hFlat e he i
  refine (exists_presheafIso_of_normalized chart.U N
    (schemeEtaleZariskiModulePresheaf chart.U ((normalChartSliceModules hX
      (normalSheafChartEtaleObject chart).object).obj ((Sheaf.moduleDirectImage dat.vA).obj flat)))
    e ha hs hr).elim fun model hm => ?_
  exact ⟨model, isChartFlatModuleModel_of_normalized F hF hStk site hX chart N _
    (bigFlatToSmallEtaleRingedTopos_spec F hF hStk site hX).choose
    dat.rEt dat.rFl dat.vA dat.square dat.eEt dat.eFl sameScheme flat hFlat model e he hm⟩

end HodgeAtoms.Stack

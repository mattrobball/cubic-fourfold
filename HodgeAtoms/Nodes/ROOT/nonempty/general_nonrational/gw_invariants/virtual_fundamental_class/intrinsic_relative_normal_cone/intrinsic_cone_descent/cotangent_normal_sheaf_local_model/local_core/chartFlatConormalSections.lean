module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.module_maps.model.api
import HodgeAtoms.Nodes.«def».chern_operations_dm_stacks.whitney_formula.segre_whitney_etale_lift
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.chartCartesianGenerators
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.natural_zariski
public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite Bicategory
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack.CotangentLocal



open CategoryTheory.Sheaf
open scoped AlgebraicGeometry
attribute [local instance] _root_.Child1
set_option quotPrecheck false in
local notation "OpenAt" P:arg W:arg =>
  let Y := (schemeStack P).toSchPseudofunctor
  let chart := ((schemeEtaleComparisonFunctor P).obj (Scheme.Etale.mk (𝟙 P))).object
  (zariskiRestrictionSiteFunctor Y P chart.v chart.isEtale).obj W




open HodgeAtoms.SchemeEtaleZariski
local notation "EtaleRing" P:arg =>
  structureSheafCommRing (StackInGroupoids.toSchPseudofunctor (schemeStack P))

set_option backward.isDefEq.respectTransparency false in
theorem chartFlatConormal_apply {U P : Scheme.{0}} (i : U ⟶ P) [IsClosedImmersion i]
    (Ω : P.Modules) (hG : ((Scheme.Modules.pullback i).obj Ω).IsQuasicoherent)
    (E V : SheafOfModules.{1} (ringCatSheaf (EtaleRing U))) (d : E ⟶ V) :
  let M := i.conormal
  let G : QuasicoherentSheaf U := ⟨_, hG⟩
  ∀ (dQC : M ⟶ G),
  let conormalIso := i.conormalObjIsoPullbackKer.symm
  let conormalLift : uliftModulePresheaf.{1} U.ringCatSheaf.obj
        ((Scheme.Modules.pullback i).obj i.ker.sheaf).val ⟶
      uliftModulePresheaf.{1} U.ringCatSheaf.obj M.obj.val :=
    PresheafOfModules.homMk
      (Functor.whiskerRight ((PresheafOfModules.toPresheaf _).map conormalIso.hom.val)
        AddCommGrpCat.uliftFunctor.{1, 0})
      (fun A r m => congrArg ULift.up ((conormalIso.hom.val.app A).hom.map_smul r m.down))
  ∀ (rU : uliftModulePresheaf.{1} U.ringCatSheaf.obj
      ((Scheme.Modules.pullback i).obj i.ker.sheaf).val ≅
        schemeEtaleZariskiModulePresheaf U E)
    (rG : uliftModulePresheaf.{1} U.ringCatSheaf.obj
      ((Scheme.Modules.pullback i).obj Ω).val ≅ schemeEtaleZariskiModulePresheaf U V)
    (fM : (uliftModulePresheaf.{1} U.ringCatSheaf.obj M.obj.val ≅ schemeEtaleZariskiModulePresheaf U E) → Prop)
    (fG : (uliftModulePresheaf.{1} U.ringCatSheaf.obj G.obj.val ≅ schemeEtaleZariskiModulePresheaf U V) → Prop),
    (∃ r, fM r ∧ HEq rU.hom (conormalLift ≫ r.hom)) → (∃ s, fG s ∧ HEq rG s) →
    (∀ r s, fM r → fG s → ∀ (A : U.Opens) (t : M.obj.val.obj (op A)),
      ((Sheaf.moduleDirectImage (etaleZariskiRingedToposMorphism U)).map d).val.app
        (op (AsSmall.equiv.functor.obj A)) (r.hom.app (op A) (ULift.up t)) =
      s.hom.app (op A) (ULift.up (dQC.hom.val.app (op A) t))) →
  ∀ (A : U.Opens) (w : Γ((Scheme.Modules.pullback i).obj i.ker.sheaf,A)),
    (d.val.app (op (OpenAt U A))).hom
      (cast (etaleZariskiDirectImage_obj_eq_top U E A) (rU.hom.app (op A) (ULift.up w))) =
    cast (etaleZariskiDirectImage_obj_eq_top U V A)
      (rG.hom.app (op A) (ULift.up ((dQC.hom.val.app (op A)).hom
        ((i.conormalObjIsoPullbackKer.inv.val.app (op A)).hom w)))) := by
  intro M G dQC conormalIso conormalLift rU rG fM fG hx hy hm A w
  obtain ⟨r, hr, he⟩ := hx
  obtain ⟨s, hs, he'⟩ := hy
  rw [eq_of_heq he, eq_of_heq he']
  let t := (i.conormalObjIsoPullbackKer.inv.val.app (op A)).hom w
  have hmap := hm r s hr hs A t
  let x := r.hom.app (op A) (ULift.up t)
  have h := etaleZariskiDirectImage_map_app_cast_open U d A
    (cast (etaleZariskiDirectImage_obj_eq_top U E A) x)
  exact h.symm.trans hmap

variable {Base : Scheme.{0}} (F : Pseudofunctor (LocallyDiscrete (Over Base)ᵒᵖ) Cat.{0, 1})
  (hF : ∀ T : (Over Base)ᵒᵖ, IsGroupoid (F.obj ⟨T⟩))
  (hStk : F.IsStack (Scheme.fppfTopology.over Base))
  (site : @StackBigFlatSite Base F (fun T => hF (op T)))
  (hX : IsDeligneMumford (StackOver.ofSlice F hF hStk).X)
  {S : StackInGroupoids.{0}}
  {p : (StackOver.ofSlice F hF hStk).X.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
  (chart : RelativeConeEmbeddingChart p)

set_option cleanup.letToHave false in
attribute [local irreducible] normalChartSliceModules in
attribute [-instance] smallSheafModuleDerivedCategory_dm_derived_base_change_comparison in
set_option backward.isDefEq.respectTransparency false in
/-- For the two fixed flat models the differential on sections is the original
quasicoherent differential applied after the conormal identification. -/
theorem chartFlatConormal_sections (Ω : chart.P.Modules)
    (dat : ChartSliceData (structureSheafCommRing (StackOver.ofSlice F hF hStk).X.toSchPseudofunctor)
      site.structureSheafAsSmall.{0,1,1} (bigFlatToSmallEtaleRingedTopos F hF hStk site hX)
      (normalSheafChartEtaleObject chart).object ((schemeChartToBigFlat F ⋙
          (AsSmall.up : F.CoGrothendieck ⥤ AsSmall.{1} F.CoGrothendieck)).obj
            (normalSheafChartEtaleObject chart))
      (geometricChartComparison
        (inducedFunctor (fun a : SchemeChartEtaleObjectData
          (StackOver.ofSlice F hF hStk).X.toSchPseudofunctor => a.object))
        (schemeChartToBigFlat F ⋙
          (AsSmall.up : F.CoGrothendieck ⥤ AsSmall.{1} F.CoGrothendieck))
        (bigFlatToSmallEtaleRingedTopos F hF hStk site hX).geometric
        (bigFlatToSmallEtaleRingedTopos_spec F hF hStk site hX).choose
        (normalSheafChartEtaleObject chart)))
    (sameScheme : (AsSmall.down.obj ((schemeChartToBigFlat F ⋙
          (AsSmall.up : F.CoGrothendieck ⥤ AsSmall.{1} F.CoGrothendieck)).obj
            (normalSheafChartEtaleObject chart))).base.left = chart.U)
    (toFlat : QuasicoherentSheaf chart.U ⥤
      SheafOfModules.{1} (ringCatSheaf (site.structureSheafAsSmall.{0,1,1}.over ((schemeChartToBigFlat F ⋙
          (AsSmall.up : F.CoGrothendieck ⥤ AsSmall.{1} F.CoGrothendieck)).obj
            (normalSheafChartEtaleObject chart)))))
    (hH : toFlat = (sameScheme ▸ (flatSlice_vectorModuleRealization F site ((schemeChartToBigFlat F ⋙
          (AsSmall.up : F.CoGrothendieck ⥤ AsSmall.{1} F.CoGrothendieck)).obj
            (normalSheafChartEtaleObject chart))).choose_spec.choose :
          QuasicoherentSheaf chart.U ⥤
            SheafOfModules.{1} (ringCatSheaf (site.structureSheafAsSmall.{0,1,1}.over ((schemeChartToBigFlat F ⋙
          (AsSmall.up : F.CoGrothendieck ⥤ AsSmall.{1} F.CoGrothendieck)).obj
            (normalSheafChartEtaleObject chart))))))
    (hG : ((Scheme.Modules.pullback chart.i).obj Ω).IsQuasicoherent) :
  letI := chart.isClosedImmersion
  let M := chart.i.conormal
  let G : QuasicoherentSheaf chart.U := ⟨_, hG⟩
  ∀ (dQC : M ⟶ G),
  let Z := normalSheafChartEtaleObject chart
  let q := (schemeChartToBigFlat F ⋙ (AsSmall.up : F.CoGrothendieck ⥤ AsSmall.{1} F.CoGrothendieck)).obj Z
  let direct := Sheaf.moduleDirectImage.{1} dat.vA
  let model := normalChartSliceModules hX Z.object
  let E : SheafOfModules.{1} (ringCatSheaf (EtaleRing chart.U)) := model.obj (direct.obj (toFlat.obj M))
  let V : SheafOfModules.{1} (ringCatSheaf (EtaleRing chart.U)) := model.obj (direct.obj (toFlat.obj G))
  let d : E ⟶ V := model.map (direct.map (toFlat.map dQC))
  let v := bigFlatToSmallEtaleRingedTopos F hF hStk site hX
  let cmp := (bigFlatToSmallEtaleRingedTopos_spec F hF hStk site hX).choose
  let fixes (N : QuasicoherentSheaf chart.U) := isChartFlatModuleModel F hF hStk site hX chart N
    v cmp dat.rEt dat.rFl dat.vA dat.square dat.eEt dat.eFl sameScheme (toFlat.obj N) (congrArg (fun G => G.obj N) hH)
  let conormalIso : (Scheme.Modules.pullback chart.i).obj chart.i.ker.sheaf ≅ (@Scheme.Hom.conormal _ _ chart.i (@IsImmersion.instOfIsClosedImmersion _ _ _ chart.isClosedImmersion)).obj :=
    letI := chart.isClosedImmersion
    chart.i.conormalObjIsoPullbackKer.symm
  let conormalLift : uliftModulePresheaf.{1} chart.U.ringCatSheaf.obj
        ((Scheme.Modules.pullback chart.i).obj chart.i.ker.sheaf).val ⟶
      uliftModulePresheaf.{1} chart.U.ringCatSheaf.obj M.obj.val :=
    PresheafOfModules.homMk
      (Functor.whiskerRight ((PresheafOfModules.toPresheaf _).map conormalIso.hom.val)
        AddCommGrpCat.uliftFunctor.{1, 0})
      (fun A r m => congrArg ULift.up ((conormalIso.hom.val.app A).hom.map_smul r m.down))
  ∀ (rU : uliftModulePresheaf.{1} chart.U.ringCatSheaf.obj
      ((Scheme.Modules.pullback chart.i).obj chart.i.ker.sheaf).val ≅
        schemeEtaleZariskiModulePresheaf chart.U E)
    (rG : uliftModulePresheaf.{1} chart.U.ringCatSheaf.obj
      ((Scheme.Modules.pullback chart.i).obj Ω).val ≅ schemeEtaleZariskiModulePresheaf chart.U V),
    (∃ r, fixes M r ∧ HEq rU.hom (conormalLift ≫ r.hom)) →
    (∃ r, fixes G r ∧ HEq rG r) →
  ∀ (A : chart.U.Opens) (w : Γ((Scheme.Modules.pullback chart.i).obj chart.i.ker.sheaf,A)),
    (d.val.app (op (OpenAt chart.U A))).hom
      (cast (etaleZariskiDirectImage_obj_eq_top chart.U E A) (rU.hom.app (op A) (ULift.up w))) =
    cast (etaleZariskiDirectImage_obj_eq_top chart.U V A)
      (rG.hom.app (op A) (ULift.up ((dQC.hom.val.app (op A)).hom
        ((chart.i.conormalObjIsoPullbackKer.inv.val.app (op A)).hom w)))) := by
  let := chart.isClosedImmersion
  intro M G dQC Z q direct model E V d v cmp fixes conormalIso conormalLift rU rG
  have hm := chartFlatModuleModel_map F hF hStk site hX chart (N := M) (M := G) dQC dat sameScheme toFlat hH
  exact fun x y => chartFlatConormal_apply chart.i Ω hG E V d dQC rU rG (fixes M) (fixes G) x y hm

end HodgeAtoms.Stack.CotangentLocal

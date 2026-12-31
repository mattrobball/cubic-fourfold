module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.global_transport_public.normalChartScalarCoherence
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_flat_coefficients_public.isChartFlatDualPointIdentification
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_atlas

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_flat_point_laws.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_flat_dual_point_equiv.api

public section
open CategoryTheory AlgebraicGeometry Opposite Limits MonoidalCategory Bicategory
open TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Pseudofunctor.StrongTrans MonObj CartesianMonoidalCategory

namespace HodgeAtoms.Stack
attribute [-instance] CategoryTheory.GrothendieckTopology.wEqualsLocallyBijective_type_max
set_option backward.isDefEq.respectTransparency false in
/-- Points represent sections of the dual naturally in the module and the test. -/
@[blueprint "HodgeAtoms.Stack.chartFlatDualPoints"]
theorem chartFlatDualPoints {Base U : Scheme.{0}}
    (F : Pseudofunctor (LocallyDiscrete (Over Base)ᵒᵖ) Cat.{0, 1})
    [∀ T : Over Base, IsGroupoid (F.obj ⟨op T⟩)]
    (site : StackBigFlatSite Base F) (q : AsSmall.{1} F.CoGrothendieck)
    (sameScheme : (AsSmall.down.obj q).base.left = U) :
      let O := site.structureSheafAsSmall.{0,1,1}
      let J := (AsSmall.down : AsSmall.{1} F.CoGrothendieck ⥤ _).inducedTopology site.siteTopology
      let Oq := O.over q
      let Flq := SheafOfModules.{1} (ringCatSheaf Oq)
      let toFlat : QuasicoherentSheaf U ⥤ Flq :=
        sameScheme ▸ (flatSlice_vectorModuleRealization F site q).choose_spec.choose
      let tests := normalSheafChartTests F q sameScheme
      let spec := relativeSpecSymmetricAlgebraAddGrp U
      let dual := toFlat.op ⋙ MonoidalClosed.internalHom.flip.obj (𝟙_ Flq) ⋙
        SheafOfModules.toSheaf (ringCatSheaf Oq)
      ∃ p : ∀ N : QuasicoherentSheaf U,
          tests.op ⋙ yoneda.obj (spec.obj (op N)).X ⋙ uliftFunctor.{1,0} ≅
            (dual.obj (op N)).obj ⋙ forget AddCommGrpCat,
        (∀ N, isChartFlatDualPointIdentification F site q sameScheme N
          (fun V x => (p N).hom.app (op V) (ULift.up x))) ∧
        (∀ N (V : Over q) (x y : tests.obj V ⟶ (spec.obj (op N)).X),
          letI := conormalTranslationGrpObjAdapter N
          (p N).hom.app (op V) (ULift.up (x * y)) =
            (p N).hom.app (op V) (ULift.up x) + (p N).hom.app (op V) (ULift.up y)) ∧
        ∀ {E H : QuasicoherentSheaf U} (d : E ⟶ H) (V : Over q)
            (v : tests.obj V ⟶ (spec.obj (op H)).X),
          (dual.map d.op).hom.app (op V) ((p H).hom.app (op V) (ULift.up v)) =
            (p E).hom.app (op V) (ULift.up (v ≫ (spec.map d.op).hom.hom)) := by
  subst U
  intro O J Oq Flq toFlat tests spec dual
  let e := fun N V => (chartFlatDualPointEquiv F site q rfl N V).choose
  have he := fun N V => (chartFlatDualPointEquiv F site q rfl N V).choose_spec
  let p : ∀ N : QuasicoherentSheaf (AsSmall.down.obj q).base.left,
      tests.op ⋙ yoneda.obj (spec.obj (op N)).X ⋙ uliftFunctor.{1,0} ≅
        (dual.obj (op N)).obj ⋙ forget AddCommGrpCat := fun N =>
    NatIso.ofComponents (fun V => (Equiv.ulift.trans (e N V.unop)).toIso)
      (fun {V W} f => by
        ext x
        exact (chartFlatPointRestrict F site q N V.unop W.unop f.unop x.down _ _
          (he N V.unop x.down) (he N W.unop _)).symm)
  refine ⟨p, ?_, ?_, ?_⟩
  · intro N
    apply isChartFlatDualPointIdentification.intro
    exact he N
  · intro N V x y
    exact chartFlatPointAdd F site q N V x y _ _ _ (he N V x) (he N V y) (he N V _)
  · intro E H d V v
    exact chartFlatPointPre F site q d V v _ _ (he H V v) (he E V _)

end HodgeAtoms.Stack

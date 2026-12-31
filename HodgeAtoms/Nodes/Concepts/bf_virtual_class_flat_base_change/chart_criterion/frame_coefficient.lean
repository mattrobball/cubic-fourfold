module

public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.conormal_frame
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.section_order_chart_data_pulled_module_compat.normalChartModulePullbackComparison.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.evaluation_coefficient.section_models.transport_naturality
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_descent_module_counit_affine_levelwise.relative_cech_counit_section_bijective_of_split_chart.relative_cech_counit_reflect_bijective_of_split.relative_cech_augmentation_pullback_face_cartesian.point_values

public section

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces MonoidalCategory
open scoped Bicategory Pseudofunctor.StrongTrans
open TauCeti.SheafOfModules (ringCatSheaf)
open HomologicalComplex

namespace HodgeAtoms.Stack

set_option quotPrecheck false in
local notation "Mod(" X ")" => SheafOfModules.{1} (ringCatSheaf (structureSheafCommRing X))

variable {X S : StackInGroupoids.{0}} {p : X.toSchPseudofunctor ⟶ S.toSchPseudofunctor}

set_option backward.isDefEq.respectTransparency false in
/-- Evaluate the mate on types by applying the module map to the pulled section. -/
theorem etaleSection_mateOnTypes (g : StackInGroupoids.Hom S X)
    (hX : IsDeligneMumford X) (hS : IsDeligneMumford S)
    (M : Mod(X.toSchPseudofunctor)) (N : Mod(S.toSchPseudofunctor))
    (a : (Sheaf.modulePullback _ _ (inducedEtaleRingedToposMorphism g hX hS)).obj M ⟶ N)
    (U : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
    (V : AlgebraicSpaceEtaleObject S.toSchPseudofunctor)
    (pt : (sectionPairPresheaf g U hX hS).obj (op V)) (x : M.val.obj (op U)) :
    (((Sheaf.modulePullbackMateOnTypes (inducedEtaleRingedToposMorphism g hX hS) M N a).hom.app
      (op U) x).hom.app (op V) pt) =
      a.val.app (op V) (etaleSectionPullbackPub g hX hS M U V pt x) := by
  refine Eq.trans ?_ (etaleEvalPub_mate_section g hX hS M N a U V pt x)
  rw [modulePullbackMateOnTypes_homEquiv_section, etaleEvalPub_apply]

set_option backward.isDefEq.respectTransparency false in
/-- A normalized comparison takes the pullback of a section at an agreeing
pair to the restriction of the original section. -/
theorem normalChartModulePullbackComparison_section (hX : IsDeligneMumford X)
    (Z : AlgebraicSpaceEtaleObject X.toSchPseudofunctor) :
    let U := ofAlgSpace Z.V
    let hU := algebraicSpace_isDeligneMumford Z.V
    let R := structureSheafCommRing X.toSchPseudofunctor
    let T := structureSheafCommRing U.toSchPseudofunctor
    let η := inducedEtaleRingedToposMorphism Z.v hX hU
    let res := SheafOfModules.overFunctor.{1} (ringCatSheaf R) Z ⋙ normalChartSliceModules hX Z
    ∀ (ordinary : Sheaf.modulePullback R T η ≅ res), normalChartModulePullbackComparison hX Z ordinary →
      ∀ (Y : Mod(X.toSchPseudofunctor)) (V : AlgebraicSpaceEtaleObject U.toSchPseudofunctor)
        (e : Y.val.obj (op Z)) (pt : (sectionPairPresheaf Z.v Z hX hU).obj (op V)),
        let B := (sliceChartFunctor hX Z).obj V
        pt.1 = EtaleSiteHom.φ B.hom →
        (∀ (Q : Scheme.{0}ᵒᵖ) (z : V.V.obj.obj Q),
          HEq (((Pseudofunctor.StrongTrans.isoApp pt.2.symm ⟨Q⟩).hom.toNatTrans).app
            (ULift.up (Discrete.mk z))) ((EtaleSiteHom.α B.hom Q z).hom)) →
        (ordinary.hom.app Y).val.app (op V) (etaleSectionPullbackPub Z.v hX hU Y Z V pt e) =
          Y.val.map B.hom.op e := by
  intro U hU R T η res ordinary ho Y V e pt B hφ hα
  exact (etaleSection_mateOnTypes Z.v hX hU Y (res.obj Y) (ordinary.hom.app Y) Z V pt e).symm.trans
    (normalChartModulePullbackComparison_normalized_eval hX Z ordinary ho Y Z V B.hom e pt hφ hα)

set_option backward.isDefEq.respectTransparency false in
/-- Evaluation of the transported conormal representative on one frame section
is its specified coefficient in the full-open module model. -/
theorem chartFrameCoefficient_top (hX : IsDeligneMumford X) (c : RelativeConeEmbeddingChart p)
    (Y : Mod(X.toSchPseudofunctor)) :
  let R := structureSheafCommRing X.toSchPseudofunctor
  let Z := (normalSheafChartEtaleObject c).object
  let hU : IsDeligneMumford (schemeStack c.U) := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj c.U)
  let RU := structureSheafCommRing (schemeStack c.U).toSchPseudofunctor
  let η : Sheaf.RingedToposMorphism R RU := inducedEtaleRingedToposMorphism c.toSource hX hU
  let pull : Mod(X.toSchPseudofunctor) ⥤ Mod((schemeStack c.U).toSchPseudofunctor) := Sheaf.modulePullback R RU η
  let trivialChart := ((schemeEtaleComparisonFunctor c.U).obj (Scheme.Etale.mk (𝟙 c.U))).object
  let opensSite := zariskiRestrictionSiteFunctor (schemeStack c.U).toSchPseudofunctor c.U trivialChart.v trivialChart.isEtale
  let opens : c.U.Opens ≌ AsSmall.{1} c.U.Opens := AsSmall.equiv
  let eps := SchemeEtaleZariski.etaleZariskiRingedToposMorphism c.U
  let uD := eqToIso (Sheaf.moduleDirectImage_comp_underlying eps)
  let res := SheafOfModules.overFunctor.{1} (ringCatSheaf R) Z
  let model := normalChartSliceModules hX Z
  let V := opensSite.obj ⊤
  let B := (sliceChartFunctor hX Z).obj V
  let L := ((Scheme.Modules.pullback c.i).obj c.i.ker.sheaf).val
  ∀ (M : Mod((schemeStack c.U).toSchPseudofunctor))
    (M' : SheafOfModules.{1} (ringCatSheaf (R.over Z)))
    (r : uliftModulePresheaf.{1} c.U.ringCatSheaf.obj L ≅ schemeEtaleZariskiModulePresheaf c.U M)
    (mEt : uliftModulePresheaf.{1} c.U.ringCatSheaf.obj L ≅ schemeEtaleZariskiModulePresheaf c.U (model.obj M'))
    (ordinary : pull ≅ res ⋙ model) (b : M ≅ model.obj M')
    (γ : pull.obj Y ⟶ M) (g : res.obj Y ⟶ M')
    (e : Y.val.obj (op Z)) (w : L.obj (op ⊤))
    (pt : (sectionPairPresheaf c.toSource Z hX hU).obj (op V)),
    (∃ f : B.left ⟶ Z, f = B.hom ∧ pt.1 = EtaleSiteHom.φ f ∧
      ∀ (Q : Scheme.{0}ᵒᵖ) (z : V.V.obj.obj Q),
        HEq (((Pseudofunctor.StrongTrans.isoApp pt.2.symm ⟨Q⟩).hom.toNatTrans).app
          (ULift.up (Discrete.mk z))) ((EtaleSiteHom.α f Q z).hom)) →
    γ.val.app (op V) (etaleSectionPullbackPub c.toSource hX hU Y Z V pt e) =
      (uD.hom.app M).hom.app (op (opens.functor.obj ⊤)) (r.hom.app (op ⊤) (ULift.up w)) →
    normalChartModulePullbackComparison hX Z ordinary →
    ((Sheaf.moduleDirectImage eps).map b.hom).val.app (op (opens.functor.obj ⊤))
      (r.hom.app (op ⊤) (ULift.up w)) = mEt.hom.app (op ⊤) (ULift.up w) →
    ordinary.hom.app Y ≫ model.map g = γ ≫ b.hom →
    g.val.app (op B) (Y.val.map B.hom.op e) =
      (uD.hom.app (model.obj M')).hom.app (op (opens.functor.obj ⊤)) (mEt.hom.app (op ⊤) (ULift.up w)) := by
  intro R Z hU RU η pull trivialChart opensSite opens eps uD res model V B L
    M M' r mEt ordinary b γ g e w pt hp hγ ho hb hg
  obtain ⟨f, rfl', hφ, hα⟩ := hp
  subst f
  let t := etaleSectionPullbackPub c.toSource hX hU Y Z V pt e
  have he := normalChartModulePullbackComparison_section hX Z ordinary ho Y V e pt hφ hα
  refine (congrArg (fun x => g.val.app (op B) x) he.symm).trans ?_
  rw [← hb]
  refine (congrArg (fun a => a.val.app (op V) t) hg).trans ?_
  change b.hom.val.app (op V) (γ.val.app (op V) t) = _
  rw [show γ.val.app (op V) t = _ from hγ]
  exact congrArg (fun a => a.hom.app (op (opens.functor.obj ⊤)) (r.hom.app (op ⊤) (ULift.up w)))
    (uD.hom.naturality b.hom).symm

end HodgeAtoms.Stack

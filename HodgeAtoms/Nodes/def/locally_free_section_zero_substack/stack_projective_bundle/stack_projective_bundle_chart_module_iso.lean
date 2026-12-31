module

public meta import HodgeAtoms.Blueprint.Attr
public import Hironaka.Scheme.ProjectiveBundle.Defs
public import TauCeti.AlgebraicGeometry.VectorBundle.Dual.Pullback

public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.stack_projective_bundle_test_map_laws
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.stackInGroupoidsCategory
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.stack_projective_bundle_test_module_native.projective_bundle_test_etale_pullback.api
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.equivariant_qcoh_derived_category_public.schemeStack_isDeligneMumford
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.native_zariski_module_lift_fully_faithful
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.etaleModuleTwoIso
import TauCeti.CategoryTheory.Sites.Descent.Yoneda

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry
open CategoryTheory.Bicategory
open HodgeAtoms.SchemeEtaleZariski
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u


variable {S : Scheme.{u}} (Y : StackOver S) (hY : IsDeligneMumford Y.X)
  (F : SheafOfModules.{u + 1} (structureSheaf Y.X.toSchPseudofunctor))
  {r : ℕ} (hF : EtaleModuleHasRank F r)

/-- The isomorphism between the ordinary small étale test pullbacks of `F₀` along the point
of the Yoneda test object of `x` and along `x` itself, for a Deligne-Mumford stack `Y₀`
with no fixed base scheme, transported along the 2-Yoneda unit. -/
private noncomputable def etalePullback_yoneda_iso
    {Y₀ : StackInGroupoids.{u}} (hY₀ : IsDeligneMumford Y₀)
    (F₀ : SheafOfModules.{u + 1} (structureSheaf Y₀.toSchPseudofunctor))
    {T : Scheme.{u}}
    (x : StackInGroupoids.Hom (schemeStack T) Y₀) :
    projectiveBundleTestEtalePullback hY₀ F₀
        (projectiveBundlePoint ⟨T, (CategoryTheory.Pseudofunctor.yonedaEquiv.{u + 1}
          Y₀.toSchPseudofunctor T).functor.obj x⟩) ≅
      projectiveBundleTestEtalePullback hY₀ F₀ x := by
  classical
  have hYoneda := CategoryTheory.Pseudofunctor.yonedaUnitIsoApp
    Y₀.toSchPseudofunctor T x
  have hpt : projectiveBundlePoint ⟨T, (CategoryTheory.Pseudofunctor.yonedaEquiv.{u + 1}
        Y₀.toSchPseudofunctor T).functor.obj x⟩ =
      CategoryTheory.Pseudofunctor.yonedaPullbackObj Y₀.toSchPseudofunctor T
        ((CategoryTheory.Pseudofunctor.yonedaEvaluation Y₀.toSchPseudofunctor T).obj x) := rfl
  refine projectiveBundleTestEtalePullbackIso hY₀ F₀ _ ≪≫ ?_ ≪≫
    (projectiveBundleTestEtalePullbackIso hY₀ F₀ x).symm
  rw [hpt]
  exact (etaleModuleTwoIso hYoneda.symm hY₀ (schemeStack_isDeligneMumford T)).app
    ((SheafOfModules.restrictScalars (structureSheafComparison Y₀).hom).obj F₀)

/-- The dual native test module of the Yoneda test object of `x` is isomorphic to the
dual native test module of `x` itself. -/
@[blueprint "stack_projective_bundle_chart_module_iso"]
theorem stack_projective_bundle_chart_module_iso {T : Scheme.{u}}
    (x : StackInGroupoids.Hom (schemeStack T) Y.X) :
    let X := Y.X.toSchPseudofunctor
    let E := CategoryTheory.Pseudofunctor.yonedaEquiv.{u + 1} X T
    let xObj := E.functor.obj x
    let tObj : X.CoGrothendieck := ⟨T, xObj⟩
    let M := (projectiveBundleTestModule hY F hF x).dual
    Nonempty ((projectiveBundleTestDual hY F hF tObj).obj ≅ M.obj) := by
  classical
  let X := Y.X.toSchPseudofunctor
  let E := CategoryTheory.Pseudofunctor.yonedaEquiv.{u + 1} X T
  let xObj := E.functor.obj x
  let tObj : X.CoGrothendieck := ⟨T, xObj⟩
  -- The étale pullbacks along the two isomorphic test morphisms are isomorphic.
  have hEtale := etalePullback_yoneda_iso hY F x
  -- Transport through the lifted direct images and the comparison isomorphisms.
  have hDirect : (Sheaf.moduleDirectImage (etaleZariskiRingedToposMorphism T)).obj
        (projectiveBundleTestEtalePullback hY F (projectiveBundlePoint tObj)) ≅
      (Sheaf.moduleDirectImage (etaleZariskiRingedToposMorphism T)).obj
        (projectiveBundleTestEtalePullback hY F x) :=
    (Sheaf.moduleDirectImage (etaleZariskiRingedToposMorphism T)).mapIso hEtale
  have hLift : (nativeZariskiModuleLift T).obj
        (projectiveBundleTestModule hY F hF (projectiveBundlePoint tObj)).obj ≅
      (nativeZariskiModuleLift T).obj
        (projectiveBundleTestModule hY F hF x).obj :=
    projectiveBundleTestModule_liftIso hY F hF (projectiveBundlePoint tObj) ≪≫ hDirect ≪≫
      (projectiveBundleTestModule_liftIso hY F hF x).symm
  -- Full faithfulness of the lift gives an isomorphism of the native modules.
  haveI := (nativeZariskiModuleLift_full_and_faithful T).1
  haveI := (nativeZariskiModuleLift_full_and_faithful T).2
  have hMod : (projectiveBundleTestModule hY F hF (projectiveBundlePoint tObj)).obj ≅
      (projectiveBundleTestModule hY F hF x).obj :=
    (nativeZariskiModuleLift T).preimageIso hLift
  -- Lift to finite locally free sheaves and dualize.
  have hFL : projectiveBundleTestModule hY F hF (projectiveBundlePoint tObj) ≅
      projectiveBundleTestModule hY F hF x :=
    CategoryTheory.ObjectProperty.isoMk _ hMod
  have hDual : (projectiveBundleTestModule hY F hF (projectiveBundlePoint tObj)).dual ≅
      (projectiveBundleTestModule hY F hF x).dual :=
    (FiniteLocallyFreeSheaf.dualFunctor.mapIso hFL.op).symm
  exact ⟨(Scheme.Modules.isFiniteLocallyFree T).ι.mapIso hDual⟩

end HodgeAtoms.Stack

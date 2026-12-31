module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».qrr_flow.three.point_line
public import HodgeAtoms.Nodes.«def».qrr_flow.three.model
import all HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.projective_bundle_test_point_arrow_public.projectiveBundlePoint
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.strongTrans_eq_of_pt
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.homOfEq
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_etale_local_frame.pullback_trans
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_pullback.api
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.stack_projective_bundle_test_module_native.projective_bundle_test_etale_pullback.api
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.etale_zariski_qc_unit_is_iso
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.equivariant_qcoh_derived_category_public.schemeStack_isDeligneMumford
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_ringed_topos_identity_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.native_zariski_module_lift_fully_faithful
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.perfect_amplitude.stack_acyclic_pushforward_base_change.scheme_direct_image

public noncomputable section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
open SchemeEtaleZariski

/-- The point of the represented stack given by the identity represents the identity map. -/
theorem qrrFlowIdentityPoint (X : Scheme.{0}) :
    projectiveBundlePoint (Y := schemeStack X) ⟨X, ⟨⟨𝟙 X⟩⟩⟩ =
      Pseudofunctor.StrongTrans.id (schemeStack X).toSchPseudofunctor := by
  apply strongTrans_eq_of_pt (P := yoneda.obj X)
  intro T x
  change pt (yoneda.obj X) x ≫ 𝟙 X = pt (yoneda.obj X) x
  exact Category.comp_id _

/-- Recover the original bundle from its Cartesian model on the represented stack. -/
theorem qrrFlowNativeModel (X : Scheme.{0}) (V : FiniteLocallyFreeSheaf X)
    (E : StackFiniteLocallyFreeModule (schemeStack X)) (r : ℕ)
    (hr : ∀ x t, (E.pullback x).rank t = r)
    (e : (SheafOfModules.restrictScalars (structureSheafComparison _).hom).obj
      (stackFiniteLocallyFree_toEtale E) ≅ (normalChartEtaleModule X).obj V.obj) :
    Nonempty ((E.pullback ⟨X, ⟨⟨𝟙 X⟩⟩⟩).obj ≅ V.obj) := by
  let S : StackOver X := ⟨schemeStack X, schemeStackMap (𝟙 X)⟩
  let y : (schemeStack X).toSchPseudofunctor.CoGrothendieck := ⟨X, ⟨⟨𝟙 X⟩⟩⟩
  let h := schemeStack_isDeligneMumford X
  let A := stackFiniteLocallyFree_toEtale E
  have hA := stackFiniteLocallyFree_toEtale_hasRank h E r hr
  let a := projectiveBundlePoint (Y := schemeStack X) y
  let i := stackProjectiveBundle_testModuleIsoPullbackCompatible S h E hr y
  let j := (Scheme.Modules.isFiniteLocallyFree X).ι.mapIso i.symm
  let k := projectiveBundleTestModule_liftIso h A hA a
  let R := Sheaf.moduleDirectImage.{1} (etaleZariskiRingedToposMorphism X)
  let G := nativeZariskiModuleLift X
  have hp : Nonempty (projectiveBundleTestEtalePullback h A a ≅
      (normalChartEtaleModule X).obj V.obj) := by
    dsimp only [a, y]
    rw [qrrFlowIdentityPoint]
    let c := Sheaf.modulePullbackTwoIso.{1} (etaleRingedToposIdentityIso (schemeStack X) h) ≪≫
      Sheaf.modulePullbackIdIso.{1} (structureSheafCommRing (schemeStack X).toSchPseudofunctor)
    exact ⟨projectiveBundleTestEtalePullbackIso h A _ ≪≫ c.app _ ≪≫ e⟩
  obtain ⟨u⟩ := hp
  have hu := etaleZariskiQcUnitIsIso X _ (nativeZariskiModuleLift_isQuasicoherent V.obj V.property)
  let v : G.obj V.obj ≅ R.obj ((normalChartEtaleModule X).obj V.obj) :=
    asIso ((Sheaf.modulePullbackDirectImageAdjunction _ _ (etaleZariskiRingedToposMorphism X)).unit.app
      (G.obj V.obj))
  obtain ⟨hfull, hfaith⟩ := nativeZariskiModuleLift_full_and_faithful X
  exact ⟨j ≪≫ G.preimageIso (k ≪≫ R.mapIso u ≪≫ v.symm)⟩

/-- Evaluation of a Cartesian model after base change is ordinary scheme pullback. -/
theorem qrrFlowModelBaseChange {X Y : Scheme.{0}} (f : X ⟶ Y)
    (M : StackFiniteLocallyFreeModule (schemeStack Y)) (V : Y.Modules)
    (e : (M.pullback ⟨Y, ⟨⟨𝟙 Y⟩⟩⟩).obj ≅ V) :
    Nonempty (((stackFiniteLocallyFree_pullback (schemeStackMap f) M).pullback
        ⟨X, ⟨⟨𝟙 X⟩⟩⟩).obj ≅ (Scheme.Modules.pullback f).obj V) := by
  rw [stackFiniteLocallyFree_pullback_pullback (schemeStackMap f) M ⟨X, ⟨⟨𝟙 X⟩⟩⟩]
  let x' : (schemeStack Y).toSchPseudofunctor.CoGrothendieck :=
    (Pseudofunctor.CoGrothendieck.map (schemeStackMap f)).obj ⟨X, ⟨⟨𝟙 X⟩⟩⟩
  let x : (schemeStack Y).toSchPseudofunctor.CoGrothendieck := ⟨Y, ⟨⟨𝟙 Y⟩⟩⟩
  have hfib : pt (yoneda.obj Y) x'.fiber =
      pt (yoneda.obj Y) (((schemeStack Y).toSchPseudofunctor.map f.op.toLoc).toFunctor.obj x.fiber) := by
    change 𝟙 X ≫ f = f ≫ 𝟙 Y
    simp
  let a : x' ⟶ x := ⟨f, homOfEq (yoneda.obj Y) hfib⟩
  obtain ⟨trans, -, -⟩ := stackFiniteLocallyFree_pullback_trans M
  let e1 : (M.pullback x').obj ≅ (Scheme.Modules.pullback f).obj (M.pullback x).obj :=
    (Scheme.Modules.isFiniteLocallyFree X).ι.mapIso (trans a).symm ≪≫
      eqToIso (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.pullback_obj_obj f (M.pullback x))
  exact ⟨e1 ≪≫ (Scheme.Modules.pullback f).mapIso e⟩
end HodgeAtoms.Stack

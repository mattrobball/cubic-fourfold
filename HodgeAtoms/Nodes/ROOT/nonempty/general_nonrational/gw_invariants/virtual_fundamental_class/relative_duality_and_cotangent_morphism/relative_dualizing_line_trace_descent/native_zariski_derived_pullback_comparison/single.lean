module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.native_zariski_derived_pullback_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.scheme_duality_arbitrary_base_change_public.schemeDegreeZeroPullbackComparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.native_zariski_derived_pullback_comparison.complexes
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.native_zariski_derived_pushforward_comparison.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.native_etale_lift_monoidal_public.nativeZariskiModuleLift_flat
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.isFiniteLocallyFree_flat
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.derived_pullback_direct_image_adjunction.cochainComparison_isIso_of_flat_kflat
import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.KFlat
import Mathlib.Algebra.Homology.Single

public section

open CategoryTheory CategoryTheory.Sheaf AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.SchemeEtaleZariski

attribute [local instance] HasDerivedCategory.standard _root_.Child1
  _root_.AlgebraicGeometry.Scheme.Modules.instHasLeftDerivedFunctorHomologicalComplexIntUpDerivedCategoryCompMapHomologicalComplexPullbackQQuasiIso_hodgeAtoms
  nativeZariskiModuleLift_additive nativeZariskiModuleLift_preservesFiniteLimits
  nativeZariskiModuleLift_preservesFiniteColimits

set_option backward.isDefEq.respectTransparency false

local notation "cochain" => ComplexShape.up ℤ

local notation "α[" f "]" => Functor.totalLeftDerivedCounit
  (Functor.mapHomologicalComplex (Scheme.Modules.pullback f) cochain ⋙ DerivedCategory.Q)
  DerivedCategory.Q (HomologicalComplex.quasiIso _ cochain)

/-- The inverse image of the native lift of a flat module, placed in degree zero, needs no
derived correction. -/
private theorem isIso_cochainComparison_liftSingle {X S : Scheme.{0}} (f : X ⟶ S)
    (N : S.Modules) (hN : Scheme.Modules.isFiniteLocallyFree S N) :
    IsIso ((ringedToposPullbackCochainComparison _ _ (zariskiLiftedRingedToposMorphism.{0,1} f)).app
      (((nativeZariskiModuleLift S).mapHomologicalComplex cochain).obj
        ((CochainComplex.singleFunctor S.Modules 0).obj N))) := by
  have hFlat : _root_.Flat.{1} (zariskiLiftedCommRingSheaf.{0,1} S).1 ((nativeZariskiModuleLift S).obj N) :=
    nativeZariskiModuleLift_flat_obj S (CategoryTheory.Sheaf.isFiniteLocallyFree_flat S.sheaf N hN)
  have := hFlat.1
  have := hFlat.2
  have hs : IsIso ((ringedToposPullbackCochainComparison _ _
      (zariskiLiftedRingedToposMorphism.{0,1} f)).app
        ((CochainComplex.singleFunctor _ 0).obj ((nativeZariskiModuleLift S).obj N))) := by
    refine Sheaf.cochainComparison_isIso_of_flat_kflat _ _
      (zariskiLiftedRingedToposMorphism.{0,1} f)
      ((CochainComplex.singleFunctor _ 0).obj ((nativeZariskiModuleLift S).obj N)) (fun n => ?_)
      (CochainComplex.isKFlat_single_of_flat ((nativeZariskiModuleLift S).obj N) 0)
    by_cases hn : n = 0
    · subst hn
      exact hFlat
    · exact Sheaf.isZero_flat.{1} (zariskiLiftedCommRingSheaf.{0,1} S).1 _
        (HomologicalComplex.isZero_single_obj_X cochain 0 ((nativeZariskiModuleLift S).obj N) n hn)
  exact (NatTrans.isIso_app_iff_of_iso _
    ((HomologicalComplex.singleMapHomologicalComplex (nativeZariskiModuleLift S) cochain 0).app N)).mpr hs

/-- On a finite locally free module in degree zero the comparison of the native Zariski lift with
derived inverse images, followed by the comparison of the derived with the ordinary inverse
image, is an isomorphism. -/
theorem nativeZariskiDerivedPullbackComparison_single_isIso {X S : Scheme.{0}} (f : X ⟶ S)
    (N : S.Modules) (hN : Scheme.Modules.isFiniteLocallyFree S N) :
    IsIso ((nativeZariskiDerivedPullbackComparison f).app
        ((DerivedCategory.singleFunctor S.Modules 0).obj N) ≫
      (nativeZariskiDerivedLift X).map (schemeDegreeZeroPullbackComparison f N)) := by
  let _ : (modulePullback _ _ (zariskiLiftedRingedToposMorphism.{0,1} f)).Additive :=
    (modulePullback_preserves_kflat_and_quasi_iso _ _ (zariskiLiftedRingedToposMorphism.{0,1} f)).choose
  let K := (CochainComplex.singleFunctor S.Modules 0).obj N
  have := isIso_cochainComparison_liftSingle f N hN
  have := HodgeAtoms.Stack.nativeZariskiLift_pullback_isIso f
  have : IsIso ((NatTrans.mapHomologicalComplex
      (HodgeAtoms.Stack.nativeZariskiLift_pullback f) cochain).app K) := by
    have : ∀ i, IsIso (((NatTrans.mapHomologicalComplex
        (HodgeAtoms.Stack.nativeZariskiLift_pullback f) cochain).app K).f i) := fun i =>
      inferInstanceAs (IsIso ((HodgeAtoms.Stack.nativeZariskiLift_pullback f).app (K.X i)))
    exact HomologicalComplex.Hom.isIso_of_components _
  have hK : IsIso ((nativeZariskiDerivedPullbackComparison f).app (DerivedCategory.Q.obj K) ≫
      (nativeZariskiDerivedLift X).map (α[f].app K)) := by
    rw [nativeZariskiDerivedPullbackComparison_app_Q f K]
    infer_instance
  have hi := (nativeZariskiDerivedPullbackComparison f).naturality
    ((DerivedCategory.singleFunctorIsoCompQ S.Modules 0).hom.app N)
  have hcmp : schemeDegreeZeroPullbackComparison f N =
      (Functor.totalLeftDerived
        (Functor.mapHomologicalComplex (Scheme.Modules.pullback f) cochain ⋙ DerivedCategory.Q)
        DerivedCategory.Q (HomologicalComplex.quasiIso _ cochain)).map
          ((DerivedCategory.singleFunctorIsoCompQ S.Modules 0).hom.app N) ≫
      α[f].app K ≫
      DerivedCategory.Q.map ((HomologicalComplex.singleMapHomologicalComplex
        (Scheme.Modules.pullback f) cochain 0).hom.app N) ≫
      (DerivedCategory.singleFunctorIsoCompQ X.Modules 0).inv.app
        ((Scheme.Modules.pullback f).obj N) := rfl
  rw [hcmp, Functor.map_comp, Functor.map_comp]
  have key : (nativeZariskiDerivedPullbackComparison f).app
        ((DerivedCategory.singleFunctor S.Modules 0).obj N) ≫
      (nativeZariskiDerivedLift X).map ((Functor.totalLeftDerived
        (Functor.mapHomologicalComplex (Scheme.Modules.pullback f) cochain ⋙ DerivedCategory.Q)
        DerivedCategory.Q (HomologicalComplex.quasiIso _ cochain)).map
          ((DerivedCategory.singleFunctorIsoCompQ S.Modules 0).hom.app N)) =
      (nativeZariskiDerivedLift S ⋙ ringedToposTotalLeftPullback _ _
        (zariskiLiftedRingedToposMorphism.{0,1} f)).map
          ((DerivedCategory.singleFunctorIsoCompQ S.Modules 0).hom.app N) ≫
        (nativeZariskiDerivedPullbackComparison f).app (DerivedCategory.Q.obj K) := hi.symm
  rw [← Category.assoc, key, Category.assoc, ← Category.assoc
    ((nativeZariskiDerivedPullbackComparison f).app (DerivedCategory.Q.obj K))]
  infer_instance

end HodgeAtoms.SchemeEtaleZariski

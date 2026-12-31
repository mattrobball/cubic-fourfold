module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.native_zariski_derived_pullback_comparison.complexes
public section

open CategoryTheory CategoryTheory.Sheaf AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

namespace HodgeAtoms
open SchemeEtaleZariski

universe u

attribute [local instance] HasDerivedCategory.standard _root_.Child1
  _root_.AlgebraicGeometry.Scheme.Modules.instHasLeftDerivedFunctorHomologicalComplexIntUpDerivedCategoryCompMapHomologicalComplexPullbackQQuasiIso_hodgeAtoms
  nativeZariskiModuleLift_additive nativeZariskiModuleLift_preservesFiniteLimits
  nativeZariskiModuleLift_preservesFiniteColimits

set_option backward.isDefEq.respectTransparency false

local notation "cochain" => ComplexShape.up ℤ

local notation "α[" f "]" => Functor.totalLeftDerivedCounit
  (Functor.mapHomologicalComplex (Scheme.Modules.pullback f) cochain ⋙ DerivedCategory.Q)
  DerivedCategory.Q (HomologicalComplex.quasiIso _ cochain)

attribute [local irreducible] nativeZariskiModuleLift zariskiLiftedRingedToposMorphism
  CategoryTheory.Sheaf.modulePullback ringedToposTotalLeftPullback
/-- The derived pullback square on a complex after applying the factorization
of the lift on the target. -/
theorem nativeZariskiDerivedPullbackComparison_app_Q_hom {X S : Scheme.{u}} (f : X ⟶ S)
    (K : CochainComplex S.Modules ℤ) :
    letI : (modulePullback _ _ (zariskiLiftedRingedToposMorphism.{u,u+1} f)).Additive :=
      (modulePullback_preserves_kflat_and_quasi_iso _ _ (zariskiLiftedRingedToposMorphism.{u,u+1} f)).choose
    (nativeZariskiDerivedPullbackComparison f).app (DerivedCategory.Q.obj K) ≫
        (nativeZariskiDerivedLift X).map (α[f].app K) ≫
          (nativeZariskiModuleLift X).mapDerivedCategoryFactors.hom.app
            (((Scheme.Modules.pullback f).mapHomologicalComplex cochain).obj K) =
      (ringedToposTotalLeftPullback _ _ (zariskiLiftedRingedToposMorphism.{u,u+1} f)).map
          ((nativeZariskiModuleLift S).mapDerivedCategoryFactors.hom.app K) ≫
        (ringedToposPullbackCochainComparison _ _ (zariskiLiftedRingedToposMorphism.{u,u+1} f)).app
          (((nativeZariskiModuleLift S).mapHomologicalComplex cochain).obj K) ≫
        DerivedCategory.Q.map ((NatTrans.mapHomologicalComplex
          (HodgeAtoms.Stack.nativeZariskiLift_pullback f) cochain).app K) := by
  let : (modulePullback _ _ (zariskiLiftedRingedToposMorphism.{u,u+1} f)).Additive :=
    (modulePullback_preserves_kflat_and_quasi_iso _ _ (zariskiLiftedRingedToposMorphism.{u,u+1} f)).choose
  rw [← Category.assoc, nativeZariskiDerivedPullbackComparison_app_Q]
  simp only [Category.assoc, Iso.inv_hom_id_app]
  erw [Category.comp_id]

end HodgeAtoms

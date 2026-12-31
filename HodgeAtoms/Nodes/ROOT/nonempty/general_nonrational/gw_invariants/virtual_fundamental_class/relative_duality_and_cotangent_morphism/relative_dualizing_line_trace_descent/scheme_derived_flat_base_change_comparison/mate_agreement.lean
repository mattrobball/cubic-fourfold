module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_derived_flat_base_change_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.schemeNodalSquareCell
import HodgeAtoms.Nodes.«def».SchemeDerivedPushforwardBaseChange.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_derived_flat_base_change_comparison.mate_agreement.factors
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_derived_flat_base_change_comparison.api

public noncomputable section

open CategoryTheory CategoryTheory.Sheaf AlgebraicGeometry HodgeAtoms.Stack
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

namespace HodgeAtoms.SchemeEtaleZariski

universe u

attribute [local instance] HasDerivedCategory.standard _root_.Child1
  _root_.AlgebraicGeometry.Scheme.Modules.instHasLeftDerivedFunctorHomologicalComplexIntUpDerivedCategoryCompMapHomologicalComplexPullbackQQuasiIso_hodgeAtoms

set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false

local notation "cochain" => ComplexShape.up ℤ
local notation:max "L(" m ")" => ringedToposTotalLeftPullback _ _ m
local notation "L[" f "]" => Functor.totalLeftDerived
  (Functor.mapHomologicalComplex (Scheme.Modules.pullback f) cochain ⋙ DerivedCategory.Q)
  DerivedCategory.Q (HomologicalComplex.quasiIso _ cochain)
local notation "J[" X "]" => nativeZariskiDerivedLift X ⋙
  L(etaleZariskiRingedToposMorphism X)
local notation "DM[" X "]" =>
  (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj X) : IsDeligneMumford (schemeStack X))

/-- The comparison of derived direct images along a Cartesian square of schemes is the mate of
the comparison of derived pullbacks. -/
theorem schemeFlatBaseChangeCmpC_eq_mate {C S C' S' : Scheme.{u}}
    (f : C ⟶ S) (g : S' ⟶ S) (f' : C' ⟶ S') (g' : C' ⟶ C)
    (sq : IsPullback g' f' f g) (K : DerivedCategory C.Modules) :
    schemeFlatBaseChangeCmpC f f' g g' sq K =
      (mateEquiv (Scheme.Modules.derivedAdjunction f) (Scheme.Modules.derivedAdjunction f')
          (Scheme.Modules.derivedPullbackSquareIso f f' g g' ⟨sq.w⟩).hom).app K := by
  delta schemeFlatBaseChangeCmpC
  exact (congrArg (fun h : CommSq g' f' f g =>
      (Scheme.Modules.derivedPushforwardBaseChange f f' g g' h).app K)
      (proof_irrel _ ⟨sq.w⟩)).trans
    (congrArg (fun t => NatTrans.app t K)
      (Scheme.Modules.derivedPushforwardBaseChange_eq_mate f f' g g' ⟨sq.w⟩))

/-- On any Cartesian square of schemes in universe `u` and any object `K` in the derived
category of modules on `C`, the native-to-étale derived base-change square commutes:
`schemeFlatBaseChangeLhs f g f' g' sq K = schemeFlatBaseChangeRhs f g f' g' sq K`. -/
theorem schemeMateAgreement {C S C' S' : Scheme.{u}}
    (f : C ⟶ S) (g : S' ⟶ S) (f' : C' ⟶ S') (g' : C' ⟶ C)
    (sq : IsPullback g' f' f g) (K : DerivedCategory C.Modules) :
    schemeFlatBaseChangeLhs f g f' g' sq K =
      schemeFlatBaseChangeRhs f g f' g' sq K := by
  rw [schemeFlatBaseChangeLhs_eq, schemeFlatBaseChangeRhs_eq,
    schemeFlatBaseChangeCmpA_eq_mate, schemeFlatBaseChangeCmpB_eq_mate,
    schemeFlatBaseChangeCmpCE_eq_mate, schemeFlatBaseChangeCmpC_eq_mate]
  exact schemeMateAgreement_mates f g f' g' sq K

end HodgeAtoms.SchemeEtaleZariski

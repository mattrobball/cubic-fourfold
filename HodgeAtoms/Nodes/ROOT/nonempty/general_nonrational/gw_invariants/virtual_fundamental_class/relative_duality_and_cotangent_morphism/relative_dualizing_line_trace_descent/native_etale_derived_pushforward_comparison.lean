module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.native_zariski_derived_pushforward_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.scheme_operations_compatibility.scheme_etale_zariski_derived_direct_image_comparison

public section

open CategoryTheory CategoryTheory.Sheaf AlgebraicGeometry HodgeAtoms.Stack
open CategoryTheory.Functor (whiskerLeft whiskerRight)
open TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

namespace HodgeAtoms.SchemeEtaleZariski

universe u

attribute [local instance] HasDerivedCategory.standard _root_.Child1

set_option quotPrecheck false in
local notation "R[" f "]" =>
  Stacks.Duality.derivedPushforward f

local notation "J[" X "]" => nativeZariskiDerivedLift X ⋙
  ringedToposTotalLeftPullback _ _ (etaleZariskiRingedToposMorphism X)

/-- Transport the native scheme-derived direct image to the small étale site
using the coefficient lift and the established change-of-topology mate. -/
@[blueprint "native_etale_derived_pushforward_comparison"]
noncomputable def nativeEtaleDerivedPushforwardComparison {X S : Scheme.{u}} (f : X ⟶ S) :
    let hX := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj X)
    let hS := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj S)
    let φ := inducedEtaleRingedToposMorphism (schemeStackMap f) hS hX
    R[f] ⋙ J[S] ⟶ J[X] ⋙ unboundedTotalDirectImage φ := by
  intro hX hS φ
  exact (Functor.associator _ _ _).inv ≫
    whiskerRight (nativeZariskiDerivedPushforwardComparison f) _ ≫
    (Functor.associator _ _ _).hom ≫
    whiskerLeft (nativeZariskiDerivedLift X) (schemeEtaleZariskiDerivedDirectImageComparison f) ≫
    (Functor.associator _ _ _).inv

end HodgeAtoms.SchemeEtaleZariski

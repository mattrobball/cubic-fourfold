module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.native_etale_derived_pushforward_comparison
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.native_etale_derived_pushforward_comparison

public section

open CategoryTheory AlgebraicGeometry CategoryTheory.Sheaf HodgeAtoms.Stack

namespace HodgeAtoms.SchemeEtaleZariski

universe u

attribute [local instance] HasDerivedCategory.standard _root_.Child1

/-- The native-to-étale comparison of derived direct images is an isomorphism at `K` as soon
as its two halves are: the native Zariski comparison at `K`, and the change-of-topology
comparison at the lift of `K`. -/
theorem nativeEtaleDerivedPushforwardComparison_app_isIso {X S : Scheme.{u}} (f : X ⟶ S)
    (K : DerivedCategory X.Modules)
    (h₁ : IsIso ((nativeZariskiDerivedPushforwardComparison f).app K))
    (h₂ : IsIso ((schemeEtaleZariskiDerivedDirectImageComparison f).app
      ((nativeZariskiDerivedLift X).obj K))) :
    IsIso ((nativeEtaleDerivedPushforwardComparison f).app K) := by
  unfold nativeEtaleDerivedPushforwardComparison
  simp only [NatTrans.comp_app, Functor.associator_inv_app, Functor.associator_hom_app,
    Functor.whiskerRight_app, Functor.whiskerLeft_app]
  infer_instance

end HodgeAtoms.SchemeEtaleZariski

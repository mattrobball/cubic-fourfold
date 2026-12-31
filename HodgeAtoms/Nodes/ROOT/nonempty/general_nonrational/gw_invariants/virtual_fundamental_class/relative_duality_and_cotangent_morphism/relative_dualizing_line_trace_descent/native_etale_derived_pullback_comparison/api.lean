module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.native_etale_derived_pullback_comparison
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.native_etale_derived_pullback_comparison

public section

open CategoryTheory CategoryTheory.Sheaf AlgebraicGeometry HodgeAtoms.Stack
open TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.SchemeEtaleZariski

universe u

attribute [local instance] HasDerivedCategory.standard _root_.Child1

set_option backward.isDefEq.respectTransparency false

/-- Components of the comparison of étale with native derived inverse images. -/
theorem nativeEtaleDerivedPullbackComparison_app {X S : Scheme.{u}} (f : X ⟶ S)
    (K : DerivedCategory S.Modules) :
    (nativeEtaleDerivedPullbackComparison f).app K =
      (schemeEtaleZariskiDerivedPullbackComparison f).inv.app ((nativeZariskiDerivedLift S).obj K) ≫
        (ringedToposTotalLeftPullback _ _ (etaleZariskiRingedToposMorphism X)).map
          ((nativeZariskiDerivedPullbackComparison f).app K) := by
  refine (Category.id_comp _).trans (congrArg (_ ≫ ·) ?_)
  exact (Category.id_comp _).trans (Category.comp_id _)

end HodgeAtoms.SchemeEtaleZariski

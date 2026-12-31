module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_quotient_equivalence.quotientComparisonSliceLift.api
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_quotient_equivalence.quotientComparisonSliceLift.api
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_quotient_equivalence.quotientComparisonShrink
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.slice_extension_total_comparison
import all HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.shrink_homs_total_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_quotient_equivalence.sliceExtensionShrinkTotal.api

public section

open CategoryTheory AlgebraicGeometry Opposite
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack.SmoothAmbientConeQuotient.ConeQuotientComparison

variable {X : Scheme.{0}} {S' S : ConeQuotientSetup X} (D : ConeQuotientComparison S' S)

attribute [local instance] ConeQuotientSetup.Q_locallySmall

/-- Total category comparison between `D.F` and `D.G_phi`. -/
theorem G_phi_totalComparison :
    ∃ comparison :
      (sliceExtensionTotalComparison S'.Q₀ ⋙ shrinkHomsTotalComparison S'.Q) ⋙
          Pseudofunctor.CoGrothendieck.map D.F ≅
        Pseudofunctor.CoGrothendieck.map D.G_phi ⋙
          (sliceExtensionTotalComparison S.Q₀ ⋙ shrinkHomsTotalComparison S.Q),
      ∀ x, Functor.IsHomLift (Over.forget X) (𝟙 x.base) (comparison.hom.app x).base := by
  exact sliceExtension_shrinkHomsMap_totalComparison.{0} D.F

end HodgeAtoms.Stack.SmoothAmbientConeQuotient.ConeQuotientComparison

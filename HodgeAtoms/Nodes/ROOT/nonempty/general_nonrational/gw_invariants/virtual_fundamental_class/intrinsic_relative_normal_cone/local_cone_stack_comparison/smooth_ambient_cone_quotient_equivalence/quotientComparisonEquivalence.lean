module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_quotient_equivalence.quotientComparisonCore
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_quotient_equivalence.quotientComparisonCore.faithful.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_quotient_equivalence.quotientComparisonCore.full.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_quotient_equivalence.comparison_local
import TauCeti.CategoryTheory.Sites.Descent.RelativeGerbe

public section

open CategoryTheory AlgebraicGeometry Opposite

namespace HodgeAtoms.Stack.SmoothAmbientConeQuotient.ConeQuotientComparison

variable {X : Scheme.{0}} {S' S : ConeQuotientSetup X} (D : ConeQuotientComparison S' S)

/-- The comparison of normal cone quotients is an equivalence on each fibre. -/
theorem F_isEquivalence (T : LocallyDiscrete (Over X)ᵒᵖ) :
    ((D.F.app T).toFunctor).IsEquivalence := by
  have := S'.Q_isStack
  have := S.Q_isStack.toIsPrestack
  have := D.F_isLocallyEssSurj
  refine Pseudofunctor.StrongTrans.isEquivalence_of_isLocallyEssSurj
    (J := Scheme.fppfTopology.over X) D.F ?_ T.as.unop
  intro U
  have := D.F_full U
  have := D.F_faithful U
  exact Functor.FullyFaithful.ofFullyFaithful (D.F.app ⟨op U⟩).toFunctor

end HodgeAtoms.Stack.SmoothAmbientConeQuotient.ConeQuotientComparison

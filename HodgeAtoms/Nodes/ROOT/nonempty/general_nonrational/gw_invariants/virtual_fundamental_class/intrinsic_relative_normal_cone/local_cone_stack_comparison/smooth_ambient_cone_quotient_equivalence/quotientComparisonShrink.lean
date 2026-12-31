module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_quotient_equivalence.quotientComparisonCore
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_quotient_equivalence.quotientComparisonEquivalence
import HodgeAtoms.Nodes.«def».stack_layer.pseudofunctor_shrink_homs.shrink_map.api

public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack.SmoothAmbientConeQuotient.ConeQuotientComparison

variable {X : Scheme.{0}} {S' S : ConeQuotientSetup X} (D : ConeQuotientComparison S' S)

attribute [local instance] ConeQuotientSetup.Q_locallySmall

/-- Transport the quotient comparison along the equivalences shrinking both hom universes. -/
def F₀ : Pseudofunctor.StrongTrans S'.Q₀ S.Q₀ :=
  Pseudofunctor.shrinkHomsMap.{0} D.F

theorem F₀_isEquivalence (U : Over X) : ((D.F₀.app ⟨op U⟩).toFunctor).IsEquivalence :=
  shrinkHomsMap_app_isEquivalence.{0} D.F ⟨op U⟩ (D.F_isEquivalence ⟨op U⟩)

end HodgeAtoms.Stack.SmoothAmbientConeQuotient.ConeQuotientComparison

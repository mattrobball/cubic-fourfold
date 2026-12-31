module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_quotient_equivalence.quotientActionMap
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_quotient_equivalence.quotientZeroSection
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_quotient_equivalence.quotientActionIsos
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_quotient_equivalence.quotientActionAssoc
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.relative_cone_pointed_action_pullback_public.pullbackStackOver
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.relative_cone_pointed_action_pullback_public.pullbackStackOver.api

public noncomputable section

open CategoryTheory Bicategory AlgebraicGeometry Limits Opposite
open TauCeti.AlgebraicGeometry HodgeAtoms.Cones
open scoped Bicategory Pseudofunctor.StrongTrans AlgebraicGeometry

namespace HodgeAtoms.Stack.SmoothAmbientConeQuotient

namespace ConeQuotientSetup

variable {X : Scheme.{0}} (S : ConeQuotientSetup X)

/-- The unit comparison of the quotient action is a 2-cell over the base: morphisms in the
fibres of the stack of the scheme `X` are unique. -/
lemma quotient_coh_unitOver :
    coherentUnitOver (schemeStack X) S.Z.X S.Z.toBase (schemeStackMap (𝟙 X))
      S.actionTrans S.actionTrans_over S.quotientUnitIso := by
  intro T z
  exact schemeStack_hom_subsingleton ⟨op T⟩ _ _ _ _

/-- The zero comparison of the quotient action is a 2-cell over the base. -/
lemma quotient_coh_zeroOver :
    coherentZeroOver (schemeStack X) S.Z.X S.Z.toBase (schemeStackMap (𝟙 X))
      S.zeroSectionTrans S.zeroSectionTrans_over S.actionTrans S.actionTrans_over
      S.quotientZeroIso := by
  intro T z
  exact schemeStack_hom_subsingleton ⟨op T⟩ _ _ _ _

/-- The multiplication comparison of the quotient action is a 2-cell over the base. -/
lemma quotient_coh_mulOver :
    coherentMulOver (schemeStack X) S.Z.X S.Z.toBase (schemeStackMap (𝟙 X))
      S.actionTrans S.actionTrans_over S.quotientAssocIso := by
  intro T s t z
  exact schemeStack_hom_subsingleton ⟨op T⟩ _ _ _ _

/-- The scalar-section restriction comparisons of the stack over `X` are the identity in the
cone-point coordinate. -/
lemma quotient_coh_restrictSectionIdentity :
    coherentRestrictSectionIdentity (schemeStack X) S.Z.X S.Z.toBase (schemeStackMap (𝟙 X))
      (fun f s => restrictSectionOfStackOver S.Z f s) := by
  intro T T' f s z
  exact restrictSectionOfStackOver_hom_app_snd S.Z f s z

end ConeQuotientSetup

end HodgeAtoms.Stack.SmoothAmbientConeQuotient

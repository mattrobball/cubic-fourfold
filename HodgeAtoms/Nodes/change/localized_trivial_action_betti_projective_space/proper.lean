module

public import HodgeAtoms.Nodes.change.localized_trivial_action_betti_proj_product_hyperplane_base
public import HodgeAtoms.Nodes.«def».stack_layer.users.vector_bundle_homotopy.pullback_proper
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.scheme_stack_chow_proper_pushforward_public.schemeStackOver_isProper
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator.proper_dm_stack_hom_is_proper

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

/-- The second projection of projective space times a separated finite-type
Deligne–Mumford stack is proper. -/
theorem projProductPr_isProper (K : Type u) [Field K] (n : ℕ)
    (Y : StackOver (Spec (CommRingCat.of K))) (hY : IsSeparatedDMFiniteType Y) :
    IsProperMorphismDMStacks
      (twoFibreProduct_dmFiniteType hY (baseStackL_dm K) (projStack_dm K n)
        (toBaseHomL Y) (toBaseHomL (projStack K n))) hY
      (StackOver.twoFibreProductSnd (toBaseHomL (projStack K n)) (toBaseHomL Y)) := by
  have hp : dmFiniteTypeProperStacks.IsProperStack (projStack K n) := by
    let f := AlgebraicGeometry.ProjectiveSpace.toSpec n K
    let : IsProper (Over.mk f).hom := inferInstanceAs (IsProper f)
    exact schemeStackOver_isProper (Over.mk f)
  exact pullback_proper (toBaseHomL (projStack K n)) (toBaseHomL Y)
    (projStack_dm K n) (baseStackL_dm K) hY
    (properDMStack_hom_isProper (projStack_dm K n) (baseStackL_dm K) hp _)

end HodgeAtoms.Stack

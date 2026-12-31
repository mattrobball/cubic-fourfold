module

public import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_truncated_virtual_class
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.localized_rankwise_top_chern_cap
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.componentwise_truncated_virtual_class
public import HodgeAtoms.Nodes.Concepts.fixed_obstruction_weight_zero_morphism
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.is_descended_moving_coefficient
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_virtual_pullback
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_stack_equivariant_inclusion_public.underlyingInclusion
import HodgeAtoms.Nodes.«def».chow.virtual_localization.resolved_pot_localization.moving_dual_summand
import HodgeAtoms.Nodes.«def».chow.virtual_localization.resolved_pot_localization.moving_weight_summand
import HodgeAtoms.Nodes.«def».stack_layer.torsor_quotient_cocone_evaluation_public.torsorQuotientCoconeDescent
import HodgeAtoms.Nodes.«def».chow.virtual_localization.is_descended_moving_coefficient.degree_zero.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.is_descended_moving_coefficient.labelled.api
import HodgeAtoms.Nodes.«def».stack_layer.trivial_action_quotient_projection_public.trivialActionQuotientProjection

public noncomputable section
open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory MonObj Pseudofunctor.StrongTrans DirectSum
namespace HodgeAtoms
attribute [local instance] smallEtaleHasDerivedCategory
attribute [local instance high] TauCeti.Ring.IsNagata.toIsNoetherian
attribute [local irreducible] stackActionQuotientSlicePresentation
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

/-- The rankwise Euler operator for the chosen degree zero moving bundle is bijective after localization. -/
theorem resolvedMoving_eulerBijective {k : Type} [Field k] {D : TorusObstructionFixedData k}
    (R : MovingBundleResolution D) :
    Function.Bijective (localizedRankwiseTopChernCap D.fixed
      (DescendedMovingBundle_spec R ▸ descendedMovingBundleChoice R).bundle) := by
  suffices aux : ∀ N : StackFiniteLocallyFreeModule (stackActionQuotient
      (TauCeti.SplitTorus.groupScheme k (ULift (Fin 1))) D.fixed.stack D.fixed.action).X,
      IsDescendedMovingCoefficient R 0 N →
      Function.Bijective (localizedRankwiseTopChernCap D.fixed N) from
    aux _ (isDescendedMovingCoefficient_bundle R
      (DescendedMovingBundle_spec R ▸ descendedMovingBundleChoice R))
  intro N hN
  refine ((isDescendedMovingCoefficient_iff_labelled R 0 N).mp hN).elim fun ε hε => ?_
  let F := D.inclusion.stack
  let hF := D.inclusion.isDM
  let G := TauCeti.SplitTorus.groupScheme k (ULift.{0} (Fin 1))
  let A := trivialCoherentAction (yonedaGrp.obj G) F.val
  refine (torsorQuotientCoconeDescent (𝟙 G) F F A (𝟙 _)).elim fun desc hd => ?_
  refine (exists_movingWeightBundle_summand (k := k) F hF (R.moving.bundles.complex.X 0)
    (R.moving.bundles.locallyFree 0) (R.moving.bundles.quasicoherent 0) (R.moving.bundles.lin 0)
    (R.moving.noZeroWeight 0) (stackFiniteLocallyFree_dual N) ε hε desc hd).elim fun l h => ?_
  refine h.elim fun n h => ?_
  refine h.elim fun E h => ?_
  have hl := h.1
  have hE := h.2.1
  refine h.2.2.elim fun C hC => ?_
  exact movingWeight_dual_summand_bijective F hF desc hd N l n E hl hE C hC

end HodgeAtoms

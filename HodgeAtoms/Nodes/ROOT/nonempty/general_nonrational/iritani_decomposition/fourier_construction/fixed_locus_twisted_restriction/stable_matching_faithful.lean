module

public import HodgeAtoms.Nodes.Concepts.fixed_component_localization_inclusion
public import HodgeAtoms.Nodes.«def».chow.localized_equivariant_chow_pushforward_public.localizedEquivariantChowPushforward
public import HodgeAtoms.Nodes.«def».stack_layer.torus_fixed_forgetful_maps_public.toOriginalOver
public import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.stable_closed
import HodgeAtoms.Nodes.«def».chow.stack_deformation_space.geometry.closed_substack_finite
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_self_intersection.off_diagonal.closed_immersion_image
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_mixed_functoriality_public.cartesian_transport
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.base_change_comparison_closed_immersion.closed_immersion_fibrewise_fully_faithful
import HodgeAtoms.Nodes.«def».chow.represented_slice_comparison
public section

open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped MonObj Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

/-- For stable maps the closed immersion follows from the loop matrix criterion.
Forgetting the fixed structure is fully faithful on each scheme fibre. -/
theorem bigJFixed_stable_matching_faithful (Y : SmoothProjectiveComplexVariety)
    [ModObj (TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))).X Y.over]
    (n : ℕ) (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over)) :
    let T := TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))
    let hT : IsSplitTorusOver T := ⟨ULift (Fin 1), inferInstance, ⟨(splitTorusOverSpecIso ℂ _).symm⟩⟩
    let X := stableMapEquivariantChowStack Y T hT n β (𝟙 T)
    letI := (torusReparametrizations_isFiltered hT).1
    ∀ R : ReparametrizedHomotopyFixedData X.stack X.action,
    IsSeparatedDMFiniteType R.stackOver ∧
      ∀ V, Nonempty (R.toOriginalOver.left.app V).toFunctor.FullyFaithful := by
  intro T hT X R
  have := (torusReparametrizations_isFiltered hT).1
  have hi := stableMapFixedStack_closedImmersion 1 Y n β R
  constructor
  · obtain ⟨Z, u, hu, -⟩ := closedSubstack_of_stackClosedImmersion R.toOriginalOver hi
    obtain ⟨v, hv, -⟩ := StackOver.exists_inverse_of_isFiberwiseEquiv u hu
    exact isSeparatedDMFiniteType_of_isFiberwiseEquiv v hv
      (isSeparatedDMFiniteType_closedSubstack X.toStackOver X.isDM Z)
  · intro V
    obtain ⟨hf, hfull⟩ := isClosedImmersion_fibrewise_fullyFaithful R.toOriginalOver.left hi V.as.unop
    exact ⟨@Functor.FullyFaithful.ofFullyFaithful _ _ _ _ _ hfull hf⟩

end HodgeAtoms

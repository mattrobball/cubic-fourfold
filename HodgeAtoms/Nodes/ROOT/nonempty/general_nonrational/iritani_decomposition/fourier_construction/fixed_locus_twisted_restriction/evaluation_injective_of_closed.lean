module

public import HodgeAtoms.Nodes.«def».stack_layer.torus_fixed_forgetful_maps_public.toOriginalOver
public import HodgeAtoms.Nodes.«def».chow.stack_closed_immersion
public import Mathlib.Basic.Complex.Basic
public import HodgeAtoms.Nodes.«def».stack_layer.stack_points_map_injective
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_homology_public.AffineEquivariantDMStack
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.base_change_comparison_closed_immersion.closed_immersion_fibrewise_fully_faithful

public section
open AlgebraicGeometry CategoryTheory Opposite HodgeAtoms.Stack TauCeti.AlgebraicGeometry
open scoped Bicategory MonObj Pseudofunctor.StrongTrans
namespace HodgeAtoms
set_option backward.isDefEq.respectTransparency false

/-- If the map forgetting the fixing is a closed immersion, it does not identify distinct points of
the reparametrized stack. -/
theorem bigJFixed_evaluation_injective_of_closed {r : ℕ} (X : AffineEquivariantDMStack ℂ r)
    (hT : IsSplitTorusOver (TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin r)))) :
    letI := (torusReparametrizations_isFiltered hT).1
    ∀ R : ReparametrizedHomotopyFixedData X.stack X.action,
      Stack.IsClosedImmersion R.toOriginalOver.left →
      Function.Injective (stackPointsMap R.toOriginalOver.left) := by
  let _ := (torusReparametrizations_isFiltered hT).1
  intro R hc
  apply stackPointsMap_injective_of_fullyFaithful
  intro U
  obtain ⟨hf,hg⟩ := isClosedImmersion_fibrewise_fullyFaithful _ hc U
  exact Functor.FullyFaithful.ofFullyFaithful _

end HodgeAtoms

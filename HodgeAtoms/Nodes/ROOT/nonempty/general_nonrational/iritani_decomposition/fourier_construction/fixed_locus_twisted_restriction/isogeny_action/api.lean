module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_chow_stack
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_restrict_action
import all HodgeAtoms.Nodes.Concepts.stable_map_equivariant_chow_stack
import all HodgeAtoms.Nodes.«def».chow.equivariant_chow_restrict_action
import HodgeAtoms.Nodes.Concepts.coherent_action_realization.restrict_group.api
import HodgeAtoms.Nodes.Concepts.coherent_stack_quotient_diagram_public.coherentStackQuotientDiagram.evaluationIdDefs

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped MonObj

namespace HodgeAtoms

local notation "Torus" r:max => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin r))

/-- Pulling the action on the target back along a torus map gives exactly
the restriction of the equivariant Chow stack of stable maps. -/
theorem bigJFixed_restrict_action {r s : ℕ} (Y : SmoothProjectiveComplexVariety)
    [ModObj (Torus r).X Y.over] (ρ : Torus s ⟶ Torus r) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over)) :
    let h (d : ℕ) : IsSplitTorusOver (Torus d) :=
      ⟨ULift (Fin d), inferInstance, ⟨(splitTorusOverSpecIso ℂ _).symm⟩⟩
    let X := stableMapEquivariantChowStack Y (Torus r) (h r) n β (𝟙 (Torus r))
    letI : ModObj (Torus s).X Y.over := CategoryTheory.Mod.scalarRestriction ρ.hom.hom Y.over
    X.restrictGroup ρ = stableMapEquivariantChowStack Y (Torus s) (h s) n β (𝟙 (Torus s)) := by
  intro h X
  let : ModObj (Torus s).X Y.over := CategoryTheory.Mod.scalarRestriction ρ.hom.hom Y.over
  let := degreeStableMapProperty_isClosed Y n β
  have he := degreeStableMapCoherentAction_restrictGroup Y (Torus r) (h r)
    (Torus s) (h s) ρ n β
  dsimp only [X, stableMapEquivariantChowStack, AffineEquivariantDMStack.restrictGroup,
    EquivariantDMStack.restrictGroup]
  simp only [
    CoherentGroupPresheafAction.restrictGroup_yonedaGrp_id, he]

end HodgeAtoms

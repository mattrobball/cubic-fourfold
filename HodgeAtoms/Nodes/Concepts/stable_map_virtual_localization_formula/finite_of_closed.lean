module

public meta import HodgeAtoms.Blueprint.Attr

public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_homology_public.AffineEquivariantDMStack
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_homology_public.toStackOver
public import HodgeAtoms.Nodes.«def».stack_layer.torus_fixed_forgetful_maps_public.toOriginalOver
public import HodgeAtoms.Nodes.«def».chow.stack_points_topology
public import Mathlib.Basic.Complex.Basic
public import HodgeAtoms.Nodes.«def».chow.stack_closed_immersion
import HodgeAtoms.Nodes.Concepts.is_mixed_stable_map_obstruction_arrow.nodal_inputs_slice
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.dmFiniteTypeProperStacks.api
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.api.realization_bundle
import HodgeAtoms.Nodes.«def».stack_layer.proper_space_hom.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.seidel_pairing_localization_formula.fixed_end_noetherian
import TauCeti.Topology.NoetherianSpace.ConnectedComponents

public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms

/-- If evaluation from the reparametrized fixed stack is a closed immersion, the fixed
locus has finitely many connected components. -/
theorem finite_reparametrizedFixedComponents_of_closed {r : ℕ} (X : AffineEquivariantDMStack ℂ r) :
    let T := TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin r))
    let hT : IsSplitTorusOver T :=
      ⟨ULift (Fin r), inferInstance, ⟨(splitTorusOverSpecIso ℂ _).symm⟩⟩
    letI := (torusReparametrizations_isFiltered hT).1
    ∀ R : ReparametrizedHomotopyFixedData X.stack X.action,
      Stack.IsClosedImmersion R.toOriginalOver.left →
      Finite (ConnectedComponents (StackPoints R.stackOver.X)) := by
  intro T hT R hclosed
  have := (torusReparametrizations_isFiltered hT).1
  let M := X.toStackOver
  have hft := X.isDM.2.2
  have : AlgebraicGeometry.IsNoetherian (Spec (CommRingCat.of ℂ)) :=
    isNoetherian_Spec.mpr inferInstance
  have hX : TopologicalSpace.NoetherianSpace (StackPoints M.X) :=
    isFiniteTypeStack_noetherianSpace hft
  have hR := @noetherianSpace_of_isClosedImmersion _ _ R.toOriginalOver.left hclosed hX
  exact @TauCeti.finite_connectedComponents_of_noetherianSpace _ _ hR

end HodgeAtoms

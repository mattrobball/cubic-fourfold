module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.«5acaf1165906981cb1c4d238»
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_homology_public.AffineEquivariantDMStack
public import HodgeAtoms.Nodes.«def».stack_layer.torus_reparametrizations.api
public import Mathlib.Basic.Complex.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.seidel_pairing_localization_formula.finite_stabilization_of_closed
public import HodgeAtoms.Nodes.«def».chow.stack_closed_immersion
public import HodgeAtoms.Nodes.«def».stack_layer.torus_fixed_forgetful_maps_public.toOriginalOver
import HodgeAtoms.Nodes.Concepts.is_mixed_stable_map_obstruction_arrow.nodal_inputs_slice
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.dmFiniteTypeProperStacks.api
import Mathlib.AlgebraicGeometry.Noetherian

public section

open AlgebraicGeometry CategoryTheory Opposite TauCeti.GroupScheme HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

local notation "S" => Spec (CommRingCat.of ℂ)

/-- When evaluation from every reparametrized fixed stack is a closed immersion, choose
presentations and one stabilizing self-isogeny for all stacks in a finite family with a common torus, for example the homology classes of one numerical degree. -/
theorem affineEquivariantDMStack_finite_stabilization_of_closed {r : ℕ} {ι : Type*} [Fintype ι]
    (X : ι → AffineEquivariantDMStack ℂ r) :
    let T := TauCeti.SplitTorus.groupScheme ℂ (ULift.{0} (Fin r))
    let hT : IsSplitTorusOver T := ⟨ULift (Fin r), inferInstance, ⟨(splitTorusOverSpecIso ℂ _).symm⟩⟩
    letI := (torusReparametrizations_isFiltered hT).1
    (∀ i, ∀ R : ReparametrizedHomotopyFixedData (X i).stack (X i).action,
      Stack.IsClosedImmersion R.toOriginalOver.left) →
    ∃ b : {b : T ⟶ T // IsIsogeny b},
    ∃ R : ∀ i, ReparametrizedHomotopyFixedData (X i).stack (X i).action,
    ∀ σ : {σ : T ⟶ T // IsIsogeny σ},
      (∃ t : {t : T ⟶ T // IsIsogeny t}, t.val ≫ b.val = σ.val) →
      ∀ i, ∀ U : (Over S)ᵒᵖ,
        (((stackUnderlying (Scheme.fppfTopology.over S)).map ((R i).colimit.cocone.leg
          (TorusReparametrizations.ofIsogeny σ.val hT σ.property))).app ⟨U⟩).toFunctor.IsEquivalence := by
  intro T hT hclosed
  let R := fun i : ι => Classical.choice
    (reparametrizedHomotopyFixedData_nonempty hT (X i).stack (X i).action)
  have hlfp (M : StackOver S) (hM : IsSeparatedDMFiniteType M) :
      ∃ U : SmoothAtlas M.X.toSchPseudofunctor, LocallyOfFinitePresentation (M.atlasStr U) := by
    obtain ⟨_, U, _, ht⟩ := (dmFiniteTypeProperStacks_isFiniteTypeStack_iff M).mp hM.2.2
    exact ⟨U, LocallyOfFinitePresentation.iff_locallyOfFiniteType.mpr ht⟩
  obtain ⟨b, hb⟩ := torusFixed_finite_stabilization_of_closed hT (fun i => (X i).stack)
    (fun i => (X i).action) (fun i => (X i).isDM.1)
    (fun i => @CompactSpace.isCompact_univ _ _ (isSeparatedDMFiniteType_compactSpace (X i).isDM))
    (fun i => isSeparatedDMFiniteType_hasQcqsDiagonal (X i).isDM)
    (fun i => hlfp _ (X i).isDM) R
    (fun i => hclosed i (R i))
  exact ⟨b, R, hb⟩

end HodgeAtoms

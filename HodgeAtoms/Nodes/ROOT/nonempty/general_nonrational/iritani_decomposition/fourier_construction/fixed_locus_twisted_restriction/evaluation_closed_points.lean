module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.fixed_component_localization_inclusion
public import HodgeAtoms.Nodes.change.stable_map_fixed_evaluation_preimage
public import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_chow_stack
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.Hom
public import Mathlib.Algebra.DualNumber
import HodgeAtoms.Nodes.«def».chow.stack_closed_immersion.api
import HodgeAtoms.Nodes.«def».qrr_flow.grr.boundary_mono
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.proper_composition.dm_stack_proper_composition
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.proper_morphism_dm_stacks.of_closed_immersion
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.proper_morphism_dm_stacks.of_closed
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.is_representable_with_of_iso
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.equivariant_qcoh_derived_category_public.schemeStack_isDeligneMumford
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.expected_dimension_and_chow_degree.holds_via_some_strong_trans_id
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.dmFiniteTypeProperStacks.api

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.evaluation_full
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator.proper_dm_stack_hom_is_proper
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator.scheme_stack_over_dm_ft

public section

open AlgebraicGeometry AlgebraicTopology.Singular CategoryTheory Opposite HodgeAtoms.Stack
open TauCeti.AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms

set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))

variable (Y : SmoothProjectiveComplexVariety) [ModObj (T).X Y.over] (hT : IsSplitTorusOver T)
  (n : ℕ) (β : IntegralSingularHomology 2 (ComplexPoint Y.over))

/-- A marked evaluation on a component of the fixed stack of stable maps is a closed immersion if it
is injective on complex points, without automorphisms, and on points over the dual numbers. -/
@[blueprint "HodgeAtoms.stableMapFixed_evaluation_isClosedImmersion"]
theorem stableMapFixed_evaluation_isClosedImmersion (m : Fin n) {L : StackOver S}
    (p : StackOver.Hom L (stableMapEquivariantChowStack Y T hT n β (𝟙 T)).toStackOver)
    {c : ConnectedComponents (StackPoints L.X)}
    (D : FixedComponentLocalizationInclusion
      (stableMapEquivariantChowStack Y T hT n β (𝟙 T)) p c) :
    let G := (StackOver.ofSlice D.stack.val D.stack.property.1 D.stack.property.2)
    let ev := D.component.left.vcomp (p.left.vcomp
      (stableMapMarkedEvaluationOver Y T hT n β (𝟙 T) m).left)
    (∀ v v' : G.X.toSchPseudofunctor.obj ⟨op S⟩,
      ((G.toBase.app ⟨op S⟩).toFunctor.obj v).down.as = 𝟙 S →
      ((ev.app ⟨op S⟩).toFunctor.obj v).down.as = ((ev.app ⟨op S⟩).toFunctor.obj v').down.as →
      Nonempty (v ≅ v') ∧ Subsingleton (v ⟶ v')) →
    (∀ v v' : G.X.toSchPseudofunctor.obj ⟨op (Spec (CommRingCat.of (DualNumber ℂ)))⟩,
      ((G.toBase.app ⟨op (Spec (CommRingCat.of (DualNumber ℂ)))⟩).toFunctor.obj v).down.as =
        Spec.map (CommRingCat.ofHom (algebraMap ℂ (DualNumber ℂ))) →
      ((ev.app ⟨op (Spec (CommRingCat.of (DualNumber ℂ)))⟩).toFunctor.obj v).down.as =
        ((ev.app ⟨op (Spec (CommRingCat.of (DualNumber ℂ)))⟩).toFunctor.obj v').down.as →
      Nonempty (v ≅ v')) →
    Stack.IsClosedImmersion ev := by
  classical
  intro G ev hpt hdual
  let e := stableMapMarkedEvaluationOver Y T hT n β (𝟙 T) m
  let iEv : StackOver.Hom (StackOver.ofSlice D.stack.val D.stack.property.1
      D.stack.property.2)
      (StackOver.ofAlgSpace ((Over.post Spaces.AlgSpace.ofScheme).obj Y.over)) :=
    @CategoryStruct.comp (Over (schemeStack S)) inferInstance _ _ _
      (@CategoryStruct.comp (Over (schemeStack S)) inferInstance _ _ _
        D.component p) e
  have hX : IsSeparatedDMFiniteType
      (StackOver.ofAlgSpace ((Over.post Spaces.AlgSpace.ofScheme).obj Y.over)) :=
    schemeStackOver_dm_ft Y.over
  have hXproper : dmFiniteTypeProperStacks.IsProperStack
      (stableMapEquivariantChowStack Y T hT n β (𝟙 T)).toStackOver :=
    (stableMapDMRealization_properties.{0} Y n β).2.2.2.2.2
  have hinclCI : Stack.IsClosedImmersion (D.component.left.vcomp p.left) :=
    (isClosedImmersion_iff_isRepresentableWith _).mpr
      (isRepresentableWith_of_iso D.overEvaluation
        ((isClosedImmersion_iff_isRepresentableWith _).mp D.closed))
  have hincl : IsProperMorphismDMStacks D.isDM
      (stableMapEquivariantChowStack Y T hT n β (𝟙 T)).isDM
      (@CategoryStruct.comp (Over (schemeStack S)) inferInstance _ _ _
        D.component p) :=
    isProperMorphismDMStacks_of_isClosedImmersion D.isDM _
      (@CategoryStruct.comp (Over (schemeStack S)) inferInstance _ _ _
        D.component p) hinclCI
  have he : IsProperMorphismDMStacks
      (stableMapEquivariantChowStack Y T hT n β (𝟙 T)).isDM hX e :=
    properDMStack_hom_isProper _ hX hXproper e
  have hi : IsProperMorphismDMStacks D.isDM hX iEv :=
    dmStackProperComposition D.isDM
      (stableMapEquivariantChowStack Y T hT n β (𝟙 T)).isDM hX
      (@CategoryStruct.comp (Over (schemeStack S)) inferInstance _ _ _
        D.component p) e hincl he
  have hff := seidelEvaluationFull G D.isDM Y.over iEv hpt hdual
  have hCI : Stack.IsClosedImmersion iEv.left :=
    isClosedImmersion_of_proper_fullyFaithful hX D.isDM iEv hi (fun W => (hff W).1) (fun W => (hff W).2)
  exact (isClosedImmersion_iff_isRepresentableWith _).mpr
    (isRepresentableWith_of_iso (Pseudofunctor.StrongTrans.associator _ _ _)
      ((isClosedImmersion_iff_isRepresentableWith _).mp hCI))

end HodgeAtoms

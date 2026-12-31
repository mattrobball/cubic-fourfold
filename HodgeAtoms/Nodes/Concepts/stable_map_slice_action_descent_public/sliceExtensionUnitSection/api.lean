module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.Concepts.scheme_stack_pullback_pair_public.schemeStackPullbackPair_snd
public import HodgeAtoms.Nodes.Concepts.stable_map_slice_action_descent_public.sliceExtensionUnitSection
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_public.ofSlice
import all HodgeAtoms.Nodes.Concepts.stable_map_slice_action_descent_public.sliceExtensionUnitSection

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Limits Opposite
open TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open HodgeAtoms.Nodes.def.stack_layer.slice_extension
open scoped Bicategory MonObj
open CategoricalPullback

namespace HodgeAtoms

universe u r









/-- The unit section is a section of the second projection `T ×_S M ⟶ M`. -/
theorem sliceExtensionUnitSection_proj {S : Scheme.{u}} (T : Grp (Over S))
    {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    (hG : ∀ U : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩))
    (hS : F.IsStack (Scheme.fppfTopology.over S)) :
    Pseudofunctor.StrongTrans.vcomp
        (sliceExtensionUnitSection T (StackOver.ofSlice F hG hS))
        (groupSchemeActionProjectionPseudofunctor T.X (StackOver.ofSlice F hG hS)) =
      Pseudofunctor.StrongTrans.id (StackOver.ofSlice F hG hS).X.toSchPseudofunctor :=
  schemeStackPullbackPair_snd _ _ _








end HodgeAtoms

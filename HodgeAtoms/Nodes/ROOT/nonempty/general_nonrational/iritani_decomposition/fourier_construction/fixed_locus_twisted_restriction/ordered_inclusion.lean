module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.family_underlying
import HodgeAtoms.Nodes.def.stack_layer.stack_over.of_slice_map.api.strong_transformation.api
public import HodgeAtoms.Nodes.Concepts.fixed_component_localization_inclusion
public import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.is_prestack_public.inclFibre
import HodgeAtoms.Nodes.«def».stack_layer.stack_action_mixed_map_public.coherentActionUnderlyingMap.api
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_map.api

public section
open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped MonObj Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
universe u
/-- A presentation of component evaluation retaining the identity-label values. -/
theorem bigJFixed_ordered_inclusion {k : Type u} [Field k] {r : ℕ}
    (X : AffineEquivariantDMStack k r) {L : StackOver (Spec (CommRingCat.of k))}
    (ev : StackOver.Hom L X.toStackOver) {c : ConnectedComponents (StackPoints L.X)}
    (I : FixedComponentLocalizationInclusion X ev c) :
    let T := TauCeti.SplitTorus.groupScheme k (ULift (Fin r))
    ∃ δ : I.stack.val ⟶ X.stack.val,
      Nonempty (@Iso _ Pseudofunctor.StrongTrans.homCategory
        (sliceExtensionMap δ) (I.component.left.vcomp ev.left)) ∧
      ∀ (V : Over (Spec (.of k))) (a : I.stack.val.obj ⟨op V⟩) (y : X.stack.val.obj ⟨op V⟩),
      HEq y ((I.equivariant.app ⟨(yonedaGrp.obj T).singleObjSection.toFunctor.obj (op V)⟩).toFunctor.obj a) →
      (δ.app ⟨op V⟩).toFunctor.obj a = y := by
  intro T
  let A := trivialCoherentAction (yonedaGrp.obj T) I.stack.val
  let δ : I.stack.val ⟶ X.stack.val := A.restrict ▸ X.action.restrict ▸
    (yonedaGrp.obj T).singleObjSection.toFunctor.toPseudofunctor.whiskerLeft I.equivariant
  refine ⟨δ,?_,fun V a y hy => coherentAction_restrict_obj T A X.action I.equivariant
    V a a HEq.rfl y hy⟩
  have h := I.overEvaluation
  dsimp only at h
  rw [coherentActionUnderlyingMap_eq,StackOver.ofSliceMap_left] at h
  exact ⟨h⟩
end HodgeAtoms

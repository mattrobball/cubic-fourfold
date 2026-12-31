module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.obstruction_morphism.geometry_witness.insertion_faithful
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_map
public import HodgeAtoms.Nodes.«def».stack_layer.representable_with
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_map.api.strong_transformation.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.rank_locus.of_slice_helpers
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.space_rep_descends_scheme_stack_map_rep

public section
open CategoryTheory Limits AlgebraicGeometry Opposite
open HodgeAtoms.Nodes.def.stack_layer.slice_extension
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false in
/-- First-mark insertion has representable slice extension when both stacks are algebraic. -/
@[blueprint "HodgeAtoms.Stack.prestableInsertion_representable"]
theorem prestableInsertion_representable (S : Scheme.{0}) (n : ℕ) :
    let F := (universalPrestableCurve.{0} n).over S
    let H := prestableCurveStack (n+1) S
    ∀ (hFG : ∀ T : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨T⟩))
      (hHG : ∀ T : (Over S)ᵒᵖ, IsGroupoid (H.obj ⟨T⟩))
      (hFS : F.IsStack (Scheme.fppfTopology.over S))
      (hHS : H.IsStack (Scheme.fppfTopology.over S)),
      IsAlgebraicStack (StackOver.ofSlice F hFG hFS).X →
      IsAlgebraicStack (StackOver.ofSlice H hHG hHS).X →
      ∀ (a : F ⟶ H), IsPrestableExtraMarkMorphism a →
        IsRepresentableWith (fun _ _ _ => True) (sliceExtensionMap a) := by
  intro F H hFG hHG hFS hHS hF hH a ha
  let X := StackOver.ofSlice F hFG hFS
  let Y := StackOver.ofSlice H hHG hHS
  let i := StackOver.ofSliceMap hFG hHG hFS hHS a
  obtain ⟨e, -⟩ := StackOver.ofSliceMap_comparison hFG hHG hFS hHS a
  have hf := ofSlice_map_faithful hFG hHG hFS hHS a
    (fun T => insertion_faithful a ha T.unop (hFG T)) i e
  rw [← StackOver.ofSliceMap_left hFG hHG hFS hHS a]
  refine ⟨X.X.isGroupoid, Y.X.isGroupoid, fun T t => ?_⟩
  suffices Nonempty (SpaceRep i.left t) from ⟨this.some, trivial⟩
  apply spaceRep_of_thin_algebraic i.left hF hH t
  intro b c d
  refine ⟨fun φ ψ => ?_⟩
  have hsnd : φ.snd = ψ.snd := Discrete.hom_eq
  have hfst : φ.fst = ψ.fst := (hf b).map_injective (by
    have h1 := φ.w
    have h2 := ψ.w
    rw [hsnd] at h1
    exact (cancel_mono d.iso.hom).1 (h1.trans h2.symm))
  exact CategoricalPullback.hom_ext hfst hsnd

end HodgeAtoms.Stack

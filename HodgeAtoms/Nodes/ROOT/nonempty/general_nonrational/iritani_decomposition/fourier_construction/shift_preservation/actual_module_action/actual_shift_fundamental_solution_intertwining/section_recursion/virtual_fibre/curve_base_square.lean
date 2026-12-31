module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_public.ofSlice
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.base_change
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.base_change.api
import HodgeAtoms.Nodes.«def».stack_layer.marked_curve_stack_is_stack
import HodgeAtoms.Nodes.«def».stack_layer.marked_curve_stack.is_groupoid
import HodgeAtoms.Nodes.«def».stack_layer.product_over_scheme.maps
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.extension_along_inclusion
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.restriction_product
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.stable_map_universal_square.cartesian_slice_comparison
import TauCeti.CategoryTheory.Sites.Descent.Over

public section

open CategoryTheory Limits Opposite Bicategory AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

local notation "res[" S "," G "]" =>
  Pseudofunctor.comp (Functor.toPseudofunctor (Functor.op (Over.forget S))) G

/-- The stack of prestable curves over any base is a stack for the fppf topology. -/
theorem prestableCurveStack_isStack (n : ℕ) (B : Scheme.{0}) :
    (prestableCurveStack n B).IsStack (Scheme.fppfTopology.over B) := by
  have := markedCurveStack_isStack.{0} n
  exact Pseudofunctor.isStack_over (F := markedCurveStack.{0} n) (J := Scheme.fppfTopology) (U := B)

/-- The restrictions of one stack `G` to schemes over `B` and over `B'` are its products with `B` and
`B'`, so for every morphism `i` from `B'` to `B` they form a cartesian square over `i`. -/
theorem exists_twoCartesian_of_restriction (G : SchPseudofunctor.{0})
    (hG : ∀ U : Scheme.{0}ᵒᵖ, IsGroupoid (G.obj ⟨U⟩)) {B B' : Scheme.{0}} (i : B' ⟶ B)
    (g : ∀ V : (Over B)ᵒᵖ, IsGroupoid (res[B,G].obj ⟨V⟩))
    (s : res[B,G].IsStack (Scheme.fppfTopology.over B))
    (g' : ∀ V : (Over B')ᵒᵖ, IsGroupoid (res[B',G].obj ⟨V⟩))
    (s' : res[B',G].IsStack (Scheme.fppfTopology.over B')) :
    ∃ (k : StackInGroupoids.Hom (StackOver.ofSlice res[B',G] g' s').X (StackOver.ofSlice res[B,G] g s).X)
      (w : (k ≫ (StackOver.ofSlice res[B,G] g s).toBase :
          (StackOver.ofSlice res[B',G] g' s').X.toSchPseudofunctor ⟶
            (schemeStack B).toSchPseudofunctor) ≅
        (StackOver.ofSlice res[B',G] g' s').toBase ≫ schemeStackMap i),
      IsTwoCartesianWithCell (StackOver.ofSlice res[B,G] g s).toBase
        (schemeStackMap i) k (StackOver.ofSlice res[B',G] g' s').toBase w := by
  obtain ⟨j, hj⟩ := exists_isSliceInclusion res[B,G]
  obtain ⟨j', hj'⟩ := exists_isSliceInclusion res[B',G]
  obtain ⟨b, hb⟩ := exists_extension_of_sliceInclusion hG hj (𝟙 res[B,G])
  obtain ⟨b', hb'⟩ := exists_extension_of_sliceInclusion hG hj' (𝟙 res[B',G])
  have p := sliceExtension_restriction_product G B hj b hb
  have p' := sliceExtension_restriction_product G B' hj' b' hb'
  obtain ⟨k, hk, ⟨w⟩⟩ := exists_hom_of_product_over_scheme b
    (StackOver.ofSlice res[B,G] g s).toBase p b'
    ((StackOver.ofSlice res[B',G] g' s').toBase ≫ schemeStackMap i)
  have hw := product_over_scheme_baseChange b (StackOver.ofSlice res[B,G] g s).toBase b'
    (StackOver.ofSlice res[B',G] g' s').toBase p p' (schemeStackMap i) k hk w
  exact ⟨k, w, IsTwoCartesianWithCell.of_square
    { isGroupoidValued_source := (StackOver.ofSlice res[B,G] g s).X.isGroupoid
      isGroupoidValued_target := (schemeStack B).isGroupoid
      isGroupoidValued_base := (schemeStack B').isGroupoid
      apex := (StackOver.ofSlice res[B',G] g' s').X.toSchPseudofunctor
      fst := k
      snd := (StackOver.ofSlice res[B',G] g' s').toBase
      comm := w
      isEquivalence := fun T => hw ⟨T⟩ } rfl HEq.rfl HEq.rfl HEq.rfl⟩

/-- The stacks of prestable curves over `B` and `B'` form a cartesian square over every morphism from
`B'` to `B`. -/
theorem exists_twoCartesian_prestableCurveStack {B B' : Scheme.{0}} (i : B' ⟶ B) (n : ℕ)
    (g : ∀ V : (Over B)ᵒᵖ, IsGroupoid ((prestableCurveStack n B).obj ⟨V⟩))
    (s : (prestableCurveStack n B).IsStack (Scheme.fppfTopology.over B))
    (g' : ∀ V : (Over B')ᵒᵖ, IsGroupoid ((prestableCurveStack n B').obj ⟨V⟩))
    (s' : (prestableCurveStack n B').IsStack (Scheme.fppfTopology.over B')) :
    ∃ (k : StackInGroupoids.Hom (StackOver.ofSlice (prestableCurveStack n B') g' s').X
        (StackOver.ofSlice (prestableCurveStack n B) g s).X)
      (w : (k ≫ (StackOver.ofSlice (prestableCurveStack n B) g s).toBase :
          (StackOver.ofSlice (prestableCurveStack n B') g' s').X.toSchPseudofunctor ⟶
            (schemeStack B).toSchPseudofunctor) ≅
        (StackOver.ofSlice (prestableCurveStack n B') g' s').toBase ≫ schemeStackMap i),
      IsTwoCartesianWithCell (StackOver.ofSlice (prestableCurveStack n B) g s).toBase
        (schemeStackMap i) k (StackOver.ofSlice (prestableCurveStack n B') g' s').toBase w :=
  exists_twoCartesian_of_restriction (markedCurveStack n) (markedCurveStack_isGroupoid n) i g s g' s'

end HodgeAtoms.Stack

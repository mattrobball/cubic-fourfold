module

public import HodgeAtoms.Nodes.Concepts.normal_cone_bundle_virtual_pullback
public import HodgeAtoms.Nodes.«def».chow.stack_closed_immersion
public import HodgeAtoms.Nodes.«def».chow.stack_rational_pushforward
public import HodgeAtoms.Nodes.«def».stack_layer.geometric_point
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_self_intersection.flat_pullback_equiv
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_self_intersection.off_diagonal.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_self_intersection.off_diagonal.closed_immersion_image
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_self_intersection.open_complement_pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.equiv_is_proper_flat_pure_dim_zero
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.localization_sequence

/-!
# The virtual pullback of a class supported away from the centre
-/

public section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Let `G` embed the normal cone of `w : W ⟶ Z` in a bundle, and let `f : M ⟶ Z` be a closed
immersion such that no geometric point of `W` has an image isomorphic to the image of a point of
`M`. Then the virtual pullback along `w` of a class pushed forward from `M` vanishes. -/
theorem normalConeBundleVirtualPullback_push_eq_zero_of_disjoint {k : Type u} [Field k]
    {W Z M : StackOver (Spec (CommRingCat.of k))} {w : StackOver.Hom W Z}
    {hW : IsSeparatedDMFiniteType W} {r : ℕ} {E : StackFiniteLocallyFreeModule W.X}
    (G : NormalConeEmbeddingInBundle w hW r E) (hZ : IsSeparatedDMFiniteType Z)
    (hM : IsSeparatedDMFiniteType M) (f : StackOver.Hom M Z) (hf : IsClosedImmersion f.left)
    (hfp : IsProperMorphismDMStacks hM hZ f)
    (hd : ∀ (pt : GeometricPoint W.X)
      (y : M.X.toSchPseudofunctor.obj ⟨op (Spec (CommRingCat.of pt.K))⟩),
      ¬ Nonempty ((f.left.app ⟨op (Spec (CommRingCat.of pt.K))⟩).toFunctor.obj y ≅
        (w.left.app ⟨op (Spec (CommRingCat.of pt.K))⟩).toFunctor.obj
          ((pt.point.app ⟨op (Spec (CommRingCat.of pt.K))⟩).toFunctor.obj
            ⟨⟨𝟙 (Spec (CommRingCat.of pt.K))⟩⟩)))
    (a : ℤ) (x : rationalChowGroup M.X a) :
    normalConeBundleVirtualPullback G hZ a (chowProperPushforward k a hM hZ f hfp x) = 0 := by
  obtain ⟨S, e, he, hef, hS⟩ := closedSubstack_of_stackClosedImmersion f hf
  obtain ⟨hSgood, _, hi, _, _, _, _⟩ := chowLocalizationSequence Z S hZ
  have hep := (equiv_isProper_flat_pureDimensionZero hM hSgood e he).1
  refine normalConeBundleVirtualPullback_eq_zero_of_spec_eq_zero G hZ a _ ?_
  refine (congrArg _ (chowProperPushforward_of_comp_eq hM hSgood hZ a e (S.inclusionOver Z) f hef
    hep hi hfp x)).trans ?_
  exact stackDeformationSpecialization_comp_closedPushforward_eq_zero_unconditional G.deformation hZ
    G.deformationFinite G.parameterFlat G.openFlat G.openDim S
    (fun pt hmem => Exists.elim ((hS _ _).mp hmem) fun y hy => hd pt y hy) a hSgood hi _

end HodgeAtoms.Stack

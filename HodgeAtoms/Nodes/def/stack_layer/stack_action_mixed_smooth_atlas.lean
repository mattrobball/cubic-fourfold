module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_mixed_quotient
public import HodgeAtoms.Nodes.«def».stack_layer.algebraic_stack
public import HodgeAtoms.Nodes.«def».stack_layer.smooth_atlas

import HodgeAtoms.Nodes.«def».stack_layer.stack_action_mixed_trivialization
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.artin_stack
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.algebraic_stack_local_on_base
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.is_representable_with_fst
import HodgeAtoms.Nodes.Concepts.stack_two_fibre_product_cartesian_cell
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_common_refinement
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_of_comp
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.finite_inertia_slice_quotient_algebraic_smooth_atlas
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.equivariant_qcoh_derived_category_public.schemeStack_isDeligneMumford
import HodgeAtoms.Nodes.«def».stack_layer.of_alg_space.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map.api
import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat

/-! # The mixed quotient of an algebraic stack has a smooth atlas -/

public section

open CategoryTheory Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

universe u

namespace HodgeAtoms.Stack

/-- If the slice quotient stack of `X` is algebraic, the mixed quotient of the action of an affine
flat finitely presented group on `X` along a torsor has a smooth atlas: the torsor trivializes the
quotient after an affine flat finitely presented surjective base change. -/
@[blueprint "stack_action_mixed_smooth_atlas"]
theorem stackActionMixedQuotient_nonempty_smoothAtlas {S : Scheme.{u}} (G : Grp (Over S))
    [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom]
    (X : FppfSliceStack S) (A : CoherentGroupPresheafAction (yonedaGrp.obj G) X.val)
    (B : Over S) (P : QuotientStackObj G.X (Over.mk (𝟙 S)) B)
    (hX : IsAlgebraicStack (StackOver.ofSlice X.val X.property.1 X.property.2).X) :
    Nonempty (SmoothAtlas (stackActionMixedQuotient G X A B P).X.toSchPseudofunctor) := by
  obtain ⟨e, he, -⟩ := stackActionMixedQuotient_trivializes G X A B P
  let Y := StackOver.ofSlice X.val X.property.1 X.property.2
  let BP := StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map P.E.hom))
  let m := stackActionMixedQuotientToBase G X A B P
  have hflat : Flat P.π.left := P.isTorsor.isFlat
  have hlfp : LocallyOfFinitePresentation P.π.left := P.isTorsor.locallyOfFinitePresentation
  have hsurj : Surjective P.π.left := P.isTorsor.isSurjective
  have hBP : IsAlgebraicStack (ofAlgSpace (AlgSpace.ofScheme.obj P.E.left)) := by
    rw [ofAlgSpace_ofScheme_eq_schemeStack]
    exact (schemeStack_isDeligneMumford P.E.left).isAlgebraicStack
  have hR : IsAlgebraicStack (StackInGroupoids.twoFiberProduct Y.toBase BP.toBase) :=
    twoFibreProduct_isAlgebraicStack Y.toBase BP.toBase hX
      (schemeStack_isDeligneMumford S).isAlgebraicStack hBP
  have : ∀ a, (e.app a).toFunctor.IsEquivalence := fun a => he a.as
  have hL : IsAlgebraicStack
      (StackInGroupoids.twoFiberProduct m.left (schemeStackMap P.π.left)) :=
    (isArtinStack_equivalence_invariant
      (CategoryTheory.Pseudofunctor.StrongTrans.equivalenceOfIsEquivalence e)).2 hR
  obtain ⟨V⟩ := hL.nonempty_smoothAtlas
  have hcart := (stackTwoFibreProductCartesianCell m.left (schemeStackMap P.π.left)).1
  have : (@Flat ⊓ @LocallyOfFinitePresentation : MorphismProperty Scheme.{u}).IsStableUnderBaseChange :=
    MorphismProperty.IsStableUnderBaseChange.inf
  have hfl : IsRepresentableWith (HoldsViaSome (@Flat ⊓ @LocallyOfFinitePresentation))
      (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} m.left (schemeStackMap P.π.left)) := by
    refine isRepresentableWith_fst_of_isTwoCartesian hcart ?_
    rw [schemeStackMap_def]
    exact schemeMap_isRepresentableWith P.π.left ⟨hflat, hlfp⟩
  have hsu : IsRepresentableWith (HoldsViaSome @Surjective)
      (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} m.left (schemeStackMap P.π.left)) := by
    refine isRepresentableWith_fst_of_isTwoCartesian hcart ?_
    rw [schemeStackMap_def]
    exact schemeMap_isRepresentableWith P.π.left hsurj
  refine finiteInertia_sliceQuotientAlgebraic_smoothAtlas V.U _
    (V.map.vcomp (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} m.left
      (schemeStackMap P.π.left))) ?_ ?_
  · refine compositionRepresentable_of_comp (fun k l hk hl => ?_) _ _ V.isSmooth hfl
    have : Smooth k := hk
    have : Flat l := hl.1
    have : LocallyOfFinitePresentation l := hl.2
    exact ⟨show Flat (k ≫ l) by infer_instance,
      show LocallyOfFinitePresentation (k ≫ l) by infer_instance⟩
  · refine compositionRepresentable_of_comp (fun k l hk hl => ?_) _ _ V.isSurjective hsu
    have : Surjective k := hk
    have : Surjective l := hl
    exact show Surjective (k ≫ l) by infer_instance

end HodgeAtoms.Stack

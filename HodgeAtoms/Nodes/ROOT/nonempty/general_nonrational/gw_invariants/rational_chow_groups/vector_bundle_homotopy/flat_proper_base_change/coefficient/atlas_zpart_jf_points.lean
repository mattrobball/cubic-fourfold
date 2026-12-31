module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.vector_bundle_homotopy.two_fibre_product_snd_over
public import TauCeti.AlgebraicGeometry.Morphisms.Flat.Rank
public import Mathlib.AlgebraicGeometry.Fiber
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.has_flat_pullback_length
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.finite_point_fiber_degree
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reducedImageFactorization
public import HodgeAtoms.Nodes.«def».stack_layer.users.flat_pullback.native_flat_morphism_public.IsFlatMorphismDMStacks
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.has_coarse_degree
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.generic_stabilizer_order_public.genericStabilizerOrder
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.chart_push_coefficient
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.two_fibre_product_stack
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.api
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.points_map_of_scheme
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.inverse_image_component_eq_of_generic_in
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.api.realization_bundle
import HodgeAtoms.Nodes.«def».chow.stack_point_of_scheme.api.ofScheme_precomp
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.stack_points_of_scheme_eq_of_modification
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.exists_base_eq_of_isTwoCartesian
import HodgeAtoms.Nodes.«def».chow.pointed_etale_chart_refinement_common_field_point
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.represented_common_open_geometry


public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack.IntegralSubstack
open scoped Pseudofunctor.StrongTrans Bicategory

namespace HodgeAtoms.Stack

universe u

open Classical in
/-- The points of the scheme-theoretic inverse image `Jf` of the closed substack
`Z` in the scheme fibre `f.fiber a` (from `closedSubstackInverseImageSchemeRep`
along `fiberι ≫ rC`, with its `2`-Cartesian square `hsqJf`) are exactly the fibre
points assigned to `Z` by `branch`. Forward: a point of `Jf` gives, through the
commutativity cell of `hsqJf`, a point of `Z` mapping to the fibre point's image
under `rC`, which by `hbranch` is a generic point of its assigned component, so
the assigned component is `Z` by maximality of inverse-image components
(`inverseImageComponent_eq_of_generic_in`). Reverse: a fibre point assigned to
`Z` lifts through the universal property of the `2`-Cartesian square at a common
field refinement of the generic point of `Z` and of the fibre point. Step of
`atlas_zpart_jf_finrank_eq`. -/
@[blueprint "atlas_zpart_jf_points"]
theorem atlasZPartJfPoints {K : Type u} [Field K]
    {X Y Y' : StackOver (Spec (CommRingCat.of K))}
    (p : StackOver.Hom X Y) (g : StackOver.Hom Y' Y)
    (g' : StackOver.Hom (StackOver.twoFibreProduct p g) X)
    (W : IntegralClosedSubstack X)
    (A C : Scheme.{u}) (a : A) (f : C ⟶ A)
    (branch : f.fiber a →
      {Z : IntegralClosedSubstack (StackOver.twoFibreProduct p g) //
        IsInverseImageComponent g' W Z})
    (rC : StackInGroupoids.Hom (schemeStack C) (StackOver.twoFibreProduct p g).X)
    (hbranch : ∀ x : f.fiber a, IsSubstackGenericPointImage
      (StackOver.twoFibreProduct p g).X (branch x).1.W
        (dmFiniteTypeProperStacks.pointOfScheme (StackOver.twoFibreProduct p g).X C rC
          (f.fiberι a x)))
    (Z : {Z : IntegralClosedSubstack (StackOver.twoFibreProduct p g) //
      IsInverseImageComponent g' W Z})
    (Jf : Scheme.{u}) (ιJf : Jf ⟶ f.fiber a)
    (rJf : StackInGroupoids.Hom (schemeStack Jf) Z.1.W.toStack)
    (hsqJf : IsTwoCartesian rJf (HodgeAtoms.schemeStackMap ιJf)
      (Z.1.W.inclusionOver (StackOver.twoFibreProduct p g)).left
      ((HodgeAtoms.schemeStackMap (f.fiberι a)).vcomp rC))
    (x : f.fiber a) :
    (∃ z : Jf, ιJf.base z = x) ↔ branch x = Z := by
  constructor
  · rintro ⟨z, hz⟩
    obtain ⟨cell⟩ := hsqJf.twoCell
    have hpt : dmFiniteTypeProperStacks.pointOfScheme
        (StackOver.twoFibreProduct p g).X C rC (f.fiberι a x)
        ∈ Set.range Z.1.W.pointsMap := by
      refine ⟨StackPoints.ofScheme rJf z, ?_⟩
      rw [ClosedSubstack.pointsMap_ofScheme, dmFiniteTypeProperStacks_pointOfScheme]
      refine (StackPoints.ofScheme_eq_of_modification cell.hom.as z).trans
        ((StackPoints.ofScheme_precomp _ _ _).trans
          ((StackPoints.ofScheme_precomp _ _ _).trans ?_))
      exact congrArg (StackPoints.ofScheme rC) (congrArg (⇑(f.fiberι a)) hz)
    have hEq := inverseImageComponent_eq_of_generic_in g' W (branch x).1 Z.1
      (branch x).2 Z.2 _ (hbranch x) hpt
    exact Subtype.ext hEq
  · intro hx
    have hgen := hbranch x
    rw [hx] at hgen
    obtain ⟨T, t, z, -, hzeq⟩ := hgen
    rw [dmFiniteTypeProperStacks_pointOfScheme,
      dmFiniteTypeProperStacks_pointOfScheme] at hzeq
    obtain ⟨L, hL, aT, aF, -, haF, ⟨α⟩⟩ := pointedEtaleChartRefinementCommonFieldPoint
      (t.vcomp (Z.1.W.inclusionOver (StackOver.twoFibreProduct p g)).left)
      ((HodgeAtoms.schemeStackMap (f.fiberι a)).vcomp rC) z x
      (hzeq.trans (StackPoints.ofScheme_precomp rC (f.fiberι a) x).symm)
    obtain ⟨l⟩ := (isSpecOfField_subsingleton hL).2
    exact exists_base_eq_of_isTwoCartesian ιJf rJf
      (Z.1.W.inclusionOver (StackOver.twoFibreProduct p g)).left
      ((HodgeAtoms.schemeStackMap (f.fiberι a)).vcomp rC) hsqJf t aT aF l x (haF l) α

end HodgeAtoms.Stack

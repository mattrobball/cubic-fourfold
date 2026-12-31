module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.vector_bundle_homotopy.two_fibre_product_snd_over
public import TauCeti.AlgebraicGeometry.Morphisms.Flat.Rank
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import Mathlib.AlgebraicGeometry.Fiber
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.has_flat_pullback_length
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.finite_point_fiber_degree
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reducedImageFactorization
public import HodgeAtoms.Nodes.«def».stack_layer.users.flat_pullback.native_flat_morphism_public.IsFlatMorphismDMStacks
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.has_coarse_degree
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.generic_stabilizer_order_public.genericStabilizerOrder
public import Mathlib.Algebra.Homology.ComplexShape
public import Mathlib.CategoryTheory.Abelian.Opposite
public import Mathlib.CategoryTheory.Limits.Shapes.Countable
public import Mathlib.CategoryTheory.Limits.Shapes.Opposites.Filtered
public import Mathlib.CategoryTheory.Monoidal.Braided.Opposite
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod
public import Mathlib.CategoryTheory.Sites.Abelian
public import Mathlib.CategoryTheory.Triangulated.Functor
public import Mathlib.Data.Int.Interval
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.etale_chart_component_generic_witness
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.point_height_substack.etale_atlas_lift_generization
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.two_cartesian_etale_chart
import HodgeAtoms.Nodes.«def».chow.stack_points_quasi_sober
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_map_embedding
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_map_isClosed_range
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.api.realization_bundle
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_etale
import TauCeti.Topology.Sober
import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack.IntegralSubstack
open scoped Pseudofunctor.StrongTrans Bicategory

namespace HodgeAtoms.Stack

universe u

open Classical in
/-- Generic points of a finite pullback chart of a composite with an
étale atlas map to the generic points of the substacks, and the source
chart is representable étale: a generic point of the integral scheme
`U_V` maps under the representable étale chart `aV` to a point of `V`
whose closure is all of `V`, and a generic point of `U_W` lying over a
generic point of `U_V` maps under `ρ ≫ aH` to a point of `W` whose
closure is all of `W` (properness of `q` and equal dimensions exclude a
proper closed subset of `W` dominating `V`; the 2-Cartesian square over
`aH ≫ q` identifies the point with a point over the generic point of
`V`, and `aH` is étale). The composite chart `ρ ≫ aH` is representable
étale as the base change of the representable étale `aV` along
`aH ≫ q`. Step of `atlasFiniteFlatPullbackChart_exists`, analogue for
the composite of `finiteFlatChartGenericPointImages` and
`chartTwoCartesianSndEtale`. -/
@[blueprint "atlas_composite_generic_point_images"]
theorem atlasCompositeGenericPointImages {K : Type u} [Field K]
    {S X : StackOver (Spec (CommRingCat.of K))}
    (W : IntegralClosedSubstack S) (V : IntegralClosedSubstack X)
    (q : StackOver.Hom (W.W.toStackOver S) (V.W.toStackOver X))
    (hq : IsProperMorphismDMStacks (closedSubstack_inherits_stack_properties S W)
      (closedSubstack_inherits_stack_properties X V) q)
    (hdense : @Dense (dmFiniteTypeProperStacks.points V.W.toStack)
      (dmFiniteTypeProperStacks.pointsTopology V.W.toStack)
      {y | ∃ a : StackFieldPoint W.W.toStack.toSchPseudofunctor,
        y = (show dmFiniteTypeProperStacks.points V.W.toStack from
          Quot.mk _ ⟨a.S, a.isSpecOfField, (q.left.app ⟨op a.S⟩).toFunctor.obj a.x⟩)})
    (hdim : W.dimension = V.dimension)
    (H : Scheme.{u})
    (aH : StackInGroupoids.Hom (schemeStack H) W.W.toStack)
    (haH : IsRepresentableWith (HoldsViaSome @Etale) aH)
    (U_W U_V : Scheme.{u}) (h : U_W ⟶ U_V) (ρ : U_W ⟶ H)
    (aV : StackInGroupoids.Hom (schemeStack U_V) V.W.toStack)
    (hfin : IsFinite h) (hredUW : IsReduced U_W) (hintUV : IsIntegral U_V)
    (hneUV : Nonempty U_V)
    (haV : IsRepresentableWith (HoldsViaSome @Etale) aV)
    (hcart : IsTwoCartesian (HodgeAtoms.schemeStackMap ρ)
      (HodgeAtoms.schemeStackMap h) (aH.vcomp q.left) aV) :
    IsRepresentableWith (HoldsViaSome @Etale)
        ((HodgeAtoms.schemeStackMap ρ).vcomp aH) ∧
    (∀ η : U_V, η ∈ genericPoints U_V →
      IsSubstackGenericPointImage X.X V.W
        (dmFiniteTypeProperStacks.pointOfScheme X.X U_V
          (aV.vcomp (V.W.inclusionOver X).left) η)) ∧
    (∀ η : U_W, η ∈ genericPoints U_W → h η ∈ genericPoints U_V →
      IsSubstackGenericPointImage S.X W.W
        (dmFiniteTypeProperStacks.pointOfScheme S.X U_W
          ((((HodgeAtoms.schemeStackMap ρ).vcomp aH).vcomp
            (W.W.inclusionOver S).left)) η)) := by
  -- `ρ` is representable étale as the top chart of the 2-Cartesian square,
  -- so its composite with the representable étale atlas `aH` is too.
  have haρ : IsRepresentableWith (HoldsViaSome @Etale)
      (HodgeAtoms.schemeStackMap ρ) :=
    isRepresentableWith_etale_of_twoCartesian h (aH.vcomp q.left)
      (HodgeAtoms.schemeStackMap ρ) aV haV hcart
  have haW : IsRepresentableWith (HoldsViaSome @Etale)
      ((HodgeAtoms.schemeStackMap ρ).vcomp aH) :=
    compositionRepresentableEtale _ _ haρ haH
  -- Transfer: a generic point of an integral substack maps under the closed
  -- inclusion of point spaces to a generic point of its range.
  have transfer : ∀ {B : Scheme.{u}} {S' : StackOver B} (Z : IntegralClosedSubstack S')
      (pt : dmFiniteTypeProperStacks.points Z.W.toStack),
      @IsGenericPoint _ (dmFiniteTypeProperStacks.pointsTopology Z.W.toStack) pt Set.univ →
      @IsGenericPoint _ (dmFiniteTypeProperStacks.pointsTopology S'.X)
        (Z.W.pointsMap pt) (Set.range Z.W.pointsMap) := by
    intro B S' Z pt hpt
    letI : TopologicalSpace (dmFiniteTypeProperStacks.points Z.W.toStack) :=
      dmFiniteTypeProperStacks.pointsTopology Z.W.toStack
    letI : TopologicalSpace (dmFiniteTypeProperStacks.points S'.X) :=
      dmFiniteTypeProperStacks.pointsTopology S'.X
    have hcont : Continuous Z.W.pointsMap := Z.W.pointsMap_embedding.continuous
    show closure {Z.W.pointsMap pt} = Set.range Z.W.pointsMap
    apply Set.Subset.antisymm
    · exact closure_minimal (Set.singleton_subset_iff.mpr ⟨pt, rfl⟩)
        Z.W.pointsMap_isClosed_range
    · have himg : Set.range Z.W.pointsMap =
          Z.W.pointsMap '' closure ({pt} : Set (dmFiniteTypeProperStacks.points Z.W.toStack)) := by
        rw [hpt.def, Set.image_univ]
      rw [himg]
      have himgcl := image_closure_subset_closure_image (s := ({pt} :
        Set (dmFiniteTypeProperStacks.points Z.W.toStack))) hcont
      rwa [Set.image_singleton] at himgcl
  -- The generic point of `U_V` maps under the étale chart `aV` to the generic
  -- point of `|V|`: lift a generization of the latter along `aV`.
  have hgenV : ∀ η : U_V, η ∈ genericPoints U_V →
      closure {StackPoints.ofScheme aV η} = Set.univ := by
    intro η hηgen
    haveI : IrreducibleSpace (StackPoints V.W.toStack) := V.irreducible
    haveI : QuasiSober (StackPoints V.W.toStack) :=
      stackPoints_quasiSober (V.W.toStackOver X) (closedSubstack_inherits_stack_properties X V)
    have hηsp : genericPoint (StackPoints V.W.toStack) ⤳ StackPoints.ofScheme aV η := by
      rw [specializes_iff_mem_closure, genericPoint_closure]
      exact Set.mem_univ _
    obtain ⟨η', hη'sp, hη'eq⟩ := etaleChart_lift_generization (V.W.toStackOver X)
      (closedSubstack_inherits_stack_properties X V) aV haV η _ hηsp
    have hη'eqη : η' = η := TauCeti.mem_genericPoints_iff.mp hηgen η' hη'sp
    have hpt : StackPoints.ofScheme aV η = genericPoint (StackPoints V.W.toStack) := by
      rw [← hη'eqη]
      exact hη'eq
    rw [hpt]
    exact genericPoint_closure _
  -- A generic point of `U_W` over a generic point of `U_V` maps under
  -- `ρ ≫ aH` (representable étale) to the generic point of `|W|`: lift a
  -- generization along it and use discreteness of the finite fibre of `h`.
  have hgenW : ∀ η : U_W, h η ∈ genericPoints U_V →
      closure {StackPoints.ofScheme ((HodgeAtoms.schemeStackMap ρ).vcomp aH) η} = Set.univ := by
    intro η hhη
    haveI : IrreducibleSpace (StackPoints W.W.toStack) := W.irreducible
    haveI : QuasiSober (StackPoints W.W.toStack) :=
      stackPoints_quasiSober (W.W.toStackOver S) (closedSubstack_inherits_stack_properties S W)
    have hη : genericPoint (StackPoints W.W.toStack) ⤳
        StackPoints.ofScheme ((HodgeAtoms.schemeStackMap ρ).vcomp aH) η := by
      rw [specializes_iff_mem_closure, genericPoint_closure]
      exact Set.mem_univ _
    obtain ⟨η', hsp, himage⟩ := etaleChart_lift_generization (W.W.toStackOver S)
      (closedSubstack_inherits_stack_properties S W)
      ((HodgeAtoms.schemeStackMap ρ).vcomp aH) haW η _ hη
    have hx : h.base η = genericPoint U_V := by
      have hgensp : genericPoint U_V ⤳ h.base η := by
        rw [specializes_iff_mem_closure, genericPoint_closure]
        exact Set.mem_univ _
      exact (TauCeti.mem_genericPoints_iff.mp hhη _ hgensp).symm
    have hYη : h.base η' ⤳ genericPoint U_V := by
      have hmap := hsp.map h.continuous
      rwa [hx] at hmap
    have hηY : genericPoint U_V ⤳ h.base η' := by
      rw [specializes_iff_mem_closure, genericPoint_closure]
      exact Set.mem_univ _
    have hη' : h.base η' = genericPoint U_V := (hYη.antisymm hηY).eq
    haveI := hfin
    have hη'eqη : η' = η :=
      (h.isDiscrete_preimage_singleton (genericPoint U_V)).eq_of_specializes hsp hη' hx
    have hpt : StackPoints.ofScheme ((HodgeAtoms.schemeStackMap ρ).vcomp aH) η =
        genericPoint (StackPoints W.W.toStack) := by
      rw [← hη'eqη]
      exact himage
    rw [hpt]
    exact genericPoint_closure _
  refine ⟨haW, fun η hηgen => ?_, fun η _ hhη => ?_⟩
  · -- Part for `U_V`: witness with `aV` itself, via its range-generic image.
    have hptV : @IsGenericPoint _ (dmFiniteTypeProperStacks.pointsTopology V.W.toStack)
        (dmFiniteTypeProperStacks.pointOfScheme V.W.toStack U_V aV η) Set.univ := by
      rw [dmFiniteTypeProperStacks_pointOfScheme]
      exact hgenV η hηgen
    have hξeq : dmFiniteTypeProperStacks.pointOfScheme X.X U_V
          (aV.vcomp (V.W.inclusionOver X).left) η =
        V.W.pointsMap (dmFiniteTypeProperStacks.pointOfScheme V.W.toStack U_V aV η) := by
      rw [dmFiniteTypeProperStacks_pointOfScheme, dmFiniteTypeProperStacks_pointOfScheme]
      rfl
    rw [hξeq]
    exact isSubstackGenericPointImage_of_isGenericPoint_range_pointsMap V _
      (transfer V _ hptV)
  · -- Part for `U_W`: witness with `ρ ≫ aH` itself, via its range-generic image.
    have hptW : @IsGenericPoint _ (dmFiniteTypeProperStacks.pointsTopology W.W.toStack)
        (dmFiniteTypeProperStacks.pointOfScheme W.W.toStack U_W
          ((HodgeAtoms.schemeStackMap ρ).vcomp aH) η) Set.univ := by
      rw [dmFiniteTypeProperStacks_pointOfScheme]
      exact hgenW η hhη
    have hξeq : dmFiniteTypeProperStacks.pointOfScheme S.X U_W
          ((((HodgeAtoms.schemeStackMap ρ).vcomp aH).vcomp
            (W.W.inclusionOver S).left)) η =
        W.W.pointsMap (dmFiniteTypeProperStacks.pointOfScheme W.W.toStack U_W
          ((HodgeAtoms.schemeStackMap ρ).vcomp aH) η) := by
      rw [dmFiniteTypeProperStacks_pointOfScheme, dmFiniteTypeProperStacks_pointOfScheme]
      rfl
    rw [hξeq]
    exact isSubstackGenericPointImage_of_isGenericPoint_range_pointsMap W _
      (transfer W _ hptW)

end HodgeAtoms.Stack

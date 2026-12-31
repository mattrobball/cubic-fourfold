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
public import Mathlib.Algebra.Homology.ComplexShape
public import Mathlib.CategoryTheory.Abelian.Opposite
public import Mathlib.CategoryTheory.Limits.Shapes.Countable
public import Mathlib.CategoryTheory.Limits.Shapes.Opposites.Filtered
public import Mathlib.CategoryTheory.Monoidal.Braided.Opposite
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod
public import Mathlib.CategoryTheory.Sites.Abelian
public import Mathlib.CategoryTheory.Triangulated.Functor
public import Mathlib.Data.Int.Interval
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.scheme_etale_generic_point_lift
import HodgeAtoms.Nodes.«def».chow.pointed_etale_chart_refinement_common_field_point
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.dm_integral_substack_generic_point_eq
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_map_injective
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_map.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.stack_points_map_of_scheme_comp
import HodgeAtoms.Nodes.«def».chow.stack_point_of_scheme.api.ofScheme_precomp
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.substack_generic_point_image

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack.IntegralSubstack
open scoped Pseudofunctor.StrongTrans Bicategory

namespace HodgeAtoms.Stack

universe u

open Classical in
/-- Generic point of the pullback scheme `A` over a generic point `a0` of the
atlas `A0` whose image in `|V|` is generic, under the chart `aV` whose generic
points map to the generic point of `V`: a point `a` of `A` over `a0`, generic
in `A` and over a generic point of `U_V`, with the same image in `|Y'|` as
`a0`. Step of `flatProperChartPullbackAtlas`. -/
@[blueprint "stack_flat_proper_chart_pullback_atlas_generic_lift"]
theorem flatProperChartPullbackAtlasGenericLift {K : Type u} [Field K]
    {Y Y' : StackOver (Spec (CommRingCat.of K))}
    (g : StackOver.Hom Y' Y) (V : IntegralClosedSubstack Y)
    (U_V : Scheme.{u}) (hint : IsIntegral U_V)
    (aV : StackInGroupoids.Hom (schemeStack U_V) V.W.toStack)
    (hgenV : ∀ η : U_V, η ∈ genericPoints U_V →
      IsSubstackGenericPointImage Y.X V.W
        (dmFiniteTypeProperStacks.pointOfScheme Y.X U_V
          (aV.vcomp (V.W.inclusionOver Y).left) η))
    (A0 : Scheme.{u}) (hA0 : IsLocallyNoetherian A0)
    (p0 : (schemeStack A0).toSchPseudofunctor.StrongTrans
      (TauCeti.Stack.twoFiberProduct.{u + 1, u} g.left (V.W.inclusionOver Y).left))
    (a0 : A0) (ha0gen : a0 ∈ genericPoints A0)
    (ha0Vgen : @IsGenericPoint _ (dmFiniteTypeProperStacks.pointsTopology V.W.toStack)
      (dmFiniteTypeProperStacks.pointOfScheme V.W.toStack A0
        (p0.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} g.left
          (V.W.inclusionOver Y).left)) a0) Set.univ)
    (A : Scheme.{u}) (s : A ⟶ U_V) (u : A ⟶ A0) (hu : Etale u)
    (hit : ∀ (L : Scheme.{u}) (f : L ⟶ U_V) (e : L ⟶ A0),
      Nonempty ((aV.app ⟨op L⟩).toFunctor.obj (ULift.up (Discrete.mk f)) ≅
        ((p0.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} g.left
          (V.W.inclusionOver Y).left)).app ⟨op L⟩).toFunctor.obj
          (ULift.up (Discrete.mk e))) →
      ∀ l0 : L, ∃ a : A, s a = f l0 ∧ u a = e l0) :
    ∃ a : A, a ∈ genericPoints A ∧ u a = a0 ∧ s a ∈ genericPoints U_V ∧
      dmFiniteTypeProperStacks.pointOfScheme Y'.X A
          (((HodgeAtoms.schemeStackMap u).vcomp p0).vcomp
            (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} g.left
              (V.W.inclusionOver Y).left)) a =
        dmFiniteTypeProperStacks.pointOfScheme Y'.X A0
          (p0.vcomp (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} g.left
            (V.W.inclusionOver Y).left)) a0 := by
  classical
  haveI : IsIntegral U_V := hint
  have hη : genericPoint U_V ∈ genericPoints U_V := by
    apply TauCeti.mem_genericPoints_iff.mpr
    intro y hy
    exact (((genericPoint_specializes y).antisymm hy).eq).symm
  set η : U_V := genericPoint U_V with hηdef
  obtain ⟨T, t, x, hgenT, heqT⟩ := hgenV η hη
  have heqV : StackPoints.ofScheme t x = StackPoints.ofScheme aV η := by
    have step1 : V.W.pointsMap (StackPoints.ofScheme t x) =
        StackPoints.ofScheme (t.vcomp (V.W.inclusionOver Y).left) x := by
      rw [← ClosedSubstack.stackPointsMap_inclusionOver Y V.W]
      exact stackPointsMap_ofScheme_comp t (V.W.inclusionOver Y).left x
    have step2 : StackPoints.ofScheme (t.vcomp (V.W.inclusionOver Y).left) x =
        StackPoints.ofScheme (aV.vcomp (V.W.inclusionOver Y).left) η := by
      exact heqT
    have step3 : StackPoints.ofScheme (aV.vcomp (V.W.inclusionOver Y).left) η =
        V.W.pointsMap (StackPoints.ofScheme aV η) := by
      rw [← ClosedSubstack.stackPointsMap_inclusionOver Y V.W]
      exact (stackPointsMap_ofScheme_comp aV (V.W.inclusionOver Y).left η).symm
    exact ClosedSubstack.pointsMap_injective V.W (step1.trans (step2.trans step3))
  have hVgen : IsGenericPoint (StackPoints.ofScheme aV η) Set.univ := by
    rw [← heqV]
    exact hgenT
  have hVeq : StackPoints.ofScheme aV η =
      StackPoints.ofScheme (p0.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} g.left
        (V.W.inclusionOver Y).left)) a0 :=
    integralSubstack_genericPoint_eq Y V aV η hVgen _ a0 ha0Vgen
  obtain ⟨L, hLfield, iU, jA0, hiU, hjA0, hiso⟩ :=
    pointedEtaleChartRefinementCommonFieldPoint aV
      (p0.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} g.left
        (V.W.inclusionOver Y).left)) η a0 hVeq
  obtain ⟨l0⟩ : Nonempty L := by
    obtain ⟨K, hK, ⟨e⟩⟩ := hLfield
    letI := hK.toField
    exact ⟨e.inv (IsLocalRing.closedPoint K)⟩
  obtain ⟨a, hsa, hua⟩ := hit L iU jA0 hiso l0
  have hua0 : u a = a0 := hua.trans (hjA0 l0)
  refine ⟨a, ?_, hua0, ?_, ?_⟩
  · exact schemeEtaleGenericPointLift hA0 u hu ha0gen hua0
  · rw [hsa, hiU l0]
    exact hη
  · set Z : StackInGroupoids :=
        TauCeti.AlgebraicGeometry.StackInGroupoids.twoFiberProduct g.left
          (V.W.inclusionOver Y).left with hZdef
    set F : StackInGroupoids.Hom Z Y'.X :=
      TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} g.left
        (V.W.inclusionOver Y).left with hFdef
    set hp0 : StackInGroupoids.Hom (schemeStack A0) Z := p0 with hp0def
    have hpre : StackPoints.ofScheme ((HodgeAtoms.schemeStackMap u).vcomp hp0) a =
        StackPoints.ofScheme hp0 (u a) := by
      rw [HodgeAtoms.schemeStackMap_def]
      exact StackPoints.ofScheme_precomp hp0 u a
    show StackPoints.ofScheme (((HodgeAtoms.schemeStackMap u).vcomp hp0).vcomp F) a =
      StackPoints.ofScheme (hp0.vcomp F) a0
    have step1 : StackPoints.ofScheme (((HodgeAtoms.schemeStackMap u).vcomp hp0).vcomp F) a =
        stackPointsMap F (StackPoints.ofScheme ((HodgeAtoms.schemeStackMap u).vcomp hp0) a) :=
      (stackPointsMap_ofScheme_comp ((HodgeAtoms.schemeStackMap u).vcomp hp0) F a).symm
    have step2 : stackPointsMap F (StackPoints.ofScheme ((HodgeAtoms.schemeStackMap u).vcomp hp0) a) =
        stackPointsMap F (StackPoints.ofScheme hp0 (u a)) :=
      congrArg (stackPointsMap F) hpre
    have step3 : stackPointsMap F (StackPoints.ofScheme hp0 (u a)) =
        StackPoints.ofScheme (hp0.vcomp F) (u a) :=
      stackPointsMap_ofScheme_comp hp0 F (u a)
    have step4 : StackPoints.ofScheme (hp0.vcomp F) (u a) =
        StackPoints.ofScheme (hp0.vcomp F) a0 := by
      rw [hua0]
    exact step1.trans (step2.trans (step3.trans step4))

end HodgeAtoms.Stack

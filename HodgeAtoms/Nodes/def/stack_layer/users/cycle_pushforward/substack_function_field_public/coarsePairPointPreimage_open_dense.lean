module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.represented_common_open_geometry
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.coarse_dense_affine_dimension.coarse_map_points_bijective
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.child1
import HodgeAtoms.Nodes.«def».chow.stack_points.api.api
public import TauCeti.AlgebraicGeometry.Morphisms.Dominant
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field_public.coarseOpenPointPreimage
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.closed_substack_over
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.coarse_moduli_space_dm_stack
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.integral_closed_substack_public.IntegralClosedSubstack
import Mathlib.CategoryTheory.Limits.Shapes.Countable
import Mathlib.CategoryTheory.Limits.Shapes.Opposites.Filtered
import Mathlib.CategoryTheory.Monoidal.Braided.Opposite
import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod
import Mathlib.CategoryTheory.Monoidal.Subcategory

/-!
# The function field of an integral closed substack

New-layer restatement (stacks over a base scheme `S`, any universe `u`; algebraic spaces are
TauCeti's `AlgSpace`) of the old file `…/cycle_pushforward/substack_function_field.lean` (stated
there over `Spec ℂ` at universe 0). Nothing here uses the complex numbers. The coarse space is
chosen from `coarseModuliSpace_exists` over a separated Noetherian base. The old `ℂ`-algebra
isomorphism of function fields becomes a ring isomorphism, determined by its compatibility with the
two open immersions.
-/

@[expose] public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Stack.IntegralSubstack
open scoped Bicategory

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory








section CoarsePairGerm

variable {B : Scheme.{u}} (X : StackOver B) (W : IntegralClosedSubstack X)


end CoarsePairGerm



/-- In the setting of `coarsePairSectionToRationalGerm` (an integral closed substack `W` of `X`
with a coarse moduli space `(M, π)`, a nonempty integral affine scheme `V` with a representable
open immersion `j : h_V ⟶ M` of dense range on points), for every nonempty affine scheme `U` with
an open immersion `i : U ⟶ V`, the set of points of `|W|` lying over the image of `U` is open and
dense in `|W|`. -/
@[blueprint "def.stack_layer.users.cycle_pushforward.substack_function_field.coarse_pair_point_preimage_open_dense"]
theorem coarsePairPointPreimage_open_dense {B : Scheme.{u}} (X : StackOver B)
    (W : IntegralClosedSubstack X) (M : AlgSpace.{u})
    (hDM : IsDeligneMumford W.W.toStack)
    (hSep : dmFiniteTypeProperStacks.IsSeparatedStack (W.W.toStackOver X))
    (hFT : dmFiniteTypeProperStacks.IsFiniteTypeStack (W.W.toStackOver X))
    (π : StackInGroupoids.Hom W.W.toStack (ofAlgSpace M))
    (hc : coarseModuliSpaceDMStack (W.W.toStackOver X) hDM hSep hFT M π)
    (V : Scheme.{u}) (hV : IsAffine V ∧ Nonempty V ∧ IsIntegral V)
    (j : yoneda.obj V ⟶ M.obj) (hj : (@IsOpenImmersion).presheaf j)
    (hd : DenseRange (Points.map j))
    (U : { U : Scheme.{u} // IsAffine U ∧ Nonempty U })
    (i : U.1 ⟶ V) [IsOpenImmersion i] :
    @IsOpen _ (dmFiniteTypeProperStacks.pointsTopology W.W.toStack)
        (coarseOpenPointPreimage (M := M.obj) π (yoneda.map i ≫ j)) ∧
      @Dense _ (dmFiniteTypeProperStacks.pointsTopology W.W.toStack)
        (coarseOpenPointPreimage (M := M.obj) π (yoneda.map i ≫ j)) := by
  classical
  let A := coarseOpenPointPreimage (M := M.obj) π (yoneda.map i ≫ j)
  letI : TopologicalSpace (dmFiniteTypeProperStacks.points W.W.toStack) :=
    dmFiniteTypeProperStacks.pointsTopology W.W.toStack
  letI : TopologicalSpace (dmFiniteTypeProperStacks.points (ofAlgSpace M)) :=
    dmFiniteTypeProperStacks.pointsTopology (ofAlgSpace M)
  letI : IrreducibleSpace (dmFiniteTypeProperStacks.points W.W.toStack) := W.irreducible
  have hBijective :=
    coarseMap_pointsBijective_overBase (W.W.toStackOver X) hDM hSep hFT M π hc
  let f := Classical.choose (stackPoints_map_continuous π)
  have hMapSpec := Classical.choose_spec (stackPoints_map_continuous π)
  let e := Classical.choose (points_space_agreement_homeomorph M)
  have hAgreement := Classical.choose_spec (points_space_agreement_homeomorph M)
  have hMapEq : (fun q => e.symm (f q)) = coarseOpenPointMap π := by
    funext q
    change StackPoints W.W.toStack at q
    refine StackPoints.ind ?_ q
    intro a
    rcases a with ⟨S, hS, x⟩
    let aF : StackFieldPoint W.W.toStack.toSchPseudofunctor :=
      ⟨S, hS, x⟩
    let aM : FieldPoint M.obj :=
      ⟨S, hS, pt M.obj ((π.app ⟨op S⟩).toFunctor.obj x)⟩
    have hF : f (StackPoints.mk aF) = e (Points.mk aM) := by
      calc
        f (StackPoints.mk aF) = f (Quot.mk _ aF) := by
          rw [StackPoints.mk_eq_quot_mk]
        _ = e (Points.mk aM) := by
          rw [hAgreement aM]
          exact hMapSpec.2 aF
    apply e.injective
    calc
      e (e.symm (f (StackPoints.mk aF))) = f (StackPoints.mk aF) := e.apply_symm_apply _
      _ = e (Points.mk aM) := hF
      _ = e (coarseOpenPointMap π (StackPoints.mk aF)) := by
        congr 1
  let jU : yoneda.obj U.1 ⟶ M.obj := yoneda.map i ≫ j
  have hi : (@IsOpenImmersion).presheaf (yoneda.map i) :=
    MorphismProperty.relative_map_iff.mpr (inferInstance : IsOpenImmersion i)
  have hJU : (@IsOpenImmersion).presheaf jU :=
    MorphismProperty.comp_mem _ _ _ hi hj
  have hRangeOpen : IsOpen (Set.range (Points.map jU)) :=
    presheafOpen_range_isOpen jU hJU
  have hOpen : IsOpen A := by
    change IsOpen (coarseOpenPointMap π ⁻¹' Set.range (Points.map jU))
    rw [← hMapEq]
    exact (e.symm.continuous.comp hMapSpec.1).isOpen_preimage _ hRangeOpen
  have hRangeNonempty : (Set.range (Points.map jU)).Nonempty := by
    obtain ⟨u⟩ := U.2.2
    exact ⟨Points.map jU (schemePoint U.1 u), ⟨schemePoint U.1 u, rfl⟩⟩
  have hNonempty : A.Nonempty := by
    change (coarseOpenPointMap π ⁻¹' Set.range (Points.map jU)).Nonempty
    rw [← hMapEq]
    obtain ⟨y, hy⟩ := hRangeNonempty
    obtain ⟨u, hu⟩ := hy
    obtain ⟨x, hx⟩ := hBijective.2 (e y)
    have hx' : e.symm (f x) = y := by
      calc
        e.symm (f x) = e.symm (e y) := congrArg e.symm hx
        _ = y := e.symm_apply_apply y
    refine ⟨x, ?_⟩
    exact ⟨u, hu.trans hx'.symm⟩
  exact ⟨hOpen, IsOpen.dense hOpen hNonempty⟩

/- The pointwise range statement is separated as a child: it is the stack-to-coarse-space
   compatibility needed before applying the open immersion argument below. -/


end HodgeAtoms.Stack

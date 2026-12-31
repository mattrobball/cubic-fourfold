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
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.has_flat_pullback_length.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.atlas_generic_point
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.scheme_prerequisites.generic_component_cycle_public.genericComponentLengthCycle.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.inverse_image_atlas_exists
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.etale_chart_stalk_length_eq

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack.IntegralSubstack
open scoped Pseudofunctor.StrongTrans Bicategory

namespace HodgeAtoms.Stack

universe u

open Classical in
/-- The stalk length at a generic point of a scheme with a representable étale
map to the inverse image is a generic flat-pullback length along the
component. Step of `flatProperChartPullbackBaseChange`. -/
@[blueprint "stack_has_flat_pullback_length_of_etale_chart"]
theorem hasFlatPullbackLength_of_etale_chart
    {B : Scheme.{u}} [IsLocallyNoetherian B] {X Y : StackOver B}
    (f : StackOver.Hom X Y) (V : IntegralClosedSubstack Y)
    (Z : IntegralClosedSubstack X) (hZ : IsInverseImageComponent f V Z)
    (hX : IsDeligneMumford X.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack X ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack X)
    (hY : IsDeligneMumford Y.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack Y ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack Y)
    (S : Scheme.{u}) (hS : IsLocallyNoetherian S)
    (p : (schemeStack S).toSchPseudofunctor.StrongTrans
      (TauCeti.Stack.twoFiberProduct.{u + 1, u} f.left (V.W.inclusionOver Y).left))
    (hp : IsRepresentableWith (HoldsViaSome @Etale) p)
    (r : StackInGroupoids.Hom (schemeStack S) X.X)
    (hr : Nonempty (@Iso _ (Pseudofunctor.StrongTrans.homCategory
        (F := (schemeStack S).toSchPseudofunctor)
        (G := X.X.toSchPseudofunctor))
      r
      (p.vcomp (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f.left
        (V.W.inclusionOver Y).left))))
    (a : S) (ha : a ∈ genericPoints S)
    (hgen : IsSubstackGenericPointImage X.X Z.W
      (dmFiniteTypeProperStacks.pointOfScheme X.X S r a)) :
    HasFlatPullbackLength f V Z
      ((Module.length (S.presheaf.stalk a) (S.presheaf.stalk a)).toNat : ℚ) := by
  obtain ⟨A, hA, pA, hpAE, hpAS⟩ := inverse_image_atlas_exists hX hY f V Z hZ
  obtain ⟨b, hbgen, hbwit⟩ := atlas_generic_point hX hY f V Z hZ A pA hpAE hpAS
  have hTb : IsSubstackGenericPointImage X.X Z.W
      (dmFiniteTypeProperStacks.pointOfScheme X.X A
        (pA.vcomp (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f.left
          (V.W.inclusionOver Y).left)) b) := hbwit
  have hlen := etaleChartStalkLengthEq f V Z A hA pA hpAE b hbgen hTb
    S hS p hp r hr a ha hgen
  refine (HasFlatPullbackLength_iff f V Z _).mpr
    ⟨hZ, A, hA, pA, hpAE, hpAS, b, hbgen, hTb, ?_⟩
  rw [@SchemeFundamentalCyclePreparation.genericComponentLengthCycle_apply A hA b hbgen,
    Int.cast_natCast, hlen]

end HodgeAtoms.Stack

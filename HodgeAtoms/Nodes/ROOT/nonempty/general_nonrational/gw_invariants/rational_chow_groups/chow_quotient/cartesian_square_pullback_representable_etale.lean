module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field_public.selectedCoarseDenseAffineOpen
public import Mathlib.CategoryTheory.Limits.Shapes.Countable
public import Mathlib.CategoryTheory.Limits.Shapes.Opposites.Filtered
public import Mathlib.CategoryTheory.Monoidal.Braided.Opposite
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod
public import Mathlib.CategoryTheory.Monoidal.Subcategory
public import Mathlib.RingTheory.HopkinsLevitzki
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.api
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.base_change_rep_etale
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.etale_quotient_chart.representable_precomp
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.is_representable_with_of_iso

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry Order
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Stack.IntegralSubstack

namespace HodgeAtoms.Stack

universe u

/-- In a 2-Cartesian square of stacks in groupoids, representability by algebraic
spaces and etaleness of the bottom arrow imply the same for the top arrow,
which is (up to the equivalence with the 2-fibre product) the pullback
projection of the bottom arrow along the right arrow. -/
@[blueprint "cartesian_square_pullback_representable_etale"]
theorem cartesianSquare_pullback_representableEtale
    {A B C D : StackInGroupoids.{u}}
    (top : StackInGroupoids.Hom A B) (left : StackInGroupoids.Hom A C)
    (right : StackInGroupoids.Hom B D) (bottom : StackInGroupoids.Hom C D)
    (hcart : IsTwoCartesian top left right bottom)
    (hbot : IsRepresentableWith (HoldsViaSome @Etale) bottom) :
    IsRepresentableWith (HoldsViaSome @Etale) top := by
  obtain ⟨cell, hlift⟩ := hcart.exists_lift_isEquivalence
  let P : StackInGroupoids.{u} :=
    TauCeti.AlgebraicGeometry.StackInGroupoids.twoFiberProduct right bottom
  let e : StackInGroupoids.Hom A P :=
    TauCeti.Stack.twoFiberProduct.lift right bottom top left cell
  let s : StackInGroupoids.Hom P B :=
    TauCeti.Stack.twoFiberProduct.fst right bottom
  have he : e.IsFiberwiseEquiv :=
    (StackInGroupoids.Hom.isFiberwiseEquiv_iff e).mpr (fun T => hlift (op T))
  have hs : IsRepresentableWith (HoldsViaSome @Etale) s :=
    isRepresentableEtale_twoFiberProduct_fst hbot B.isGroupoid right
  have hcomp := IsRepresentableWith.precomp_fiberwiseEquiv e he s hs
  exact isRepresentableWith_of_iso
    (TauCeti.Stack.twoFiberProduct.liftCompFst right bottom top left cell) hcomp

end HodgeAtoms.Stack

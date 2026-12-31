module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import HodgeAtoms.Nodes.«def».stack_layer.representable_with
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.api
import HodgeAtoms.Nodes.«def».stack_layer.space_rep_first_projection.two_fibre_product_fst_is_representable_with
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.etale_quotient_chart.representable_precomp
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.two_fibre_product_stack
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.is_representable_with_of_iso
import TauCeti.CategoryTheory.Bicategory.Functor.TwoFiberProduct

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- The first projection of a 2-Cartesian square inherits representability with a
property from the second morphism of the cospan, by base change along the first
projection morphism. -/
@[blueprint "two_cartesian_stack_square.is_representable_with_fst"]
theorem isRepresentableWith_fst_of_isTwoCartesian
    {W W' X C : StackInGroupoids.{u}} {fst : StackInGroupoids.Hom W' W}
    {snd : StackInGroupoids.Hom W' X} {h : StackInGroupoids.Hom W C}
    {aSt : StackInGroupoids.Hom X C} {P : BaseHomProperty.{u}}
    (hCart : IsTwoCartesian fst snd h aSt)
    (haSt : IsRepresentableWith P aSt) :
    IsRepresentableWith P fst := by
  obtain ⟨cellW, hlift⟩ := hCart.exists_lift_isEquivalence
  apply isRepresentableWith_of_iso
    (TauCeti.Stack.twoFiberProduct.liftCompFst.{u + 1, u} h aSt fst snd cellW)
  let L : StackInGroupoids.Hom W' (twoFibreProductStack h aSt) :=
    TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} h aSt fst snd cellW
  let fstc : StackInGroupoids.Hom (twoFibreProductStack h aSt) W :=
    TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} h aSt
  exact IsRepresentableWith.precomp_fiberwiseEquiv L
    ((StackInGroupoids.Hom.isFiberwiseEquiv_iff L).2 (fun b => hlift (op b))) fstc
    (twoFiberProductFst_isRepresentableWith_gen h aSt W.isGroupoid X.isGroupoid haSt)

end HodgeAtoms.Stack

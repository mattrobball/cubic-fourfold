module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import HodgeAtoms.Nodes.def.stack_layer.representable_with
public import HodgeAtoms.Nodes.def.stack_layer.holds_via_some_etale_presentation
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.api
import HodgeAtoms.Nodes.def.stack_layer.users.cycle_pushforward.two_fibre_product_stack
import HodgeAtoms.Nodes.def.stack_layer.users.dm_stacks.base_change_rep_etale
import HodgeAtoms.Nodes.def.stack_layer.users.cycle_pushforward.etale_quotient_chart.representable_precomp
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.is_representable_with_of_iso

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry Order
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- The upper chart in a 2-Cartesian square is representable étale when
the lower chart is representable étale. -/
@[blueprint "two_cartesian_etale_chart"]
theorem isRepresentableWith_etale_of_twoCartesian {𝒱 𝒲 : StackInGroupoids.{u}}
    {U_W U_V : Scheme.{u}} (h : U_W ⟶ U_V)
    (q : StackInGroupoids.Hom 𝒲 𝒱)
    (aW : StackInGroupoids.Hom (schemeStack U_W) 𝒲)
    (aV : StackInGroupoids.Hom (schemeStack U_V) 𝒱)
    (haV : IsRepresentableWith (HoldsViaSome @Etale) aV)
    (hcart : IsTwoCartesian aW (HodgeAtoms.schemeStackMap h) q aV) :
    IsRepresentableWith (HoldsViaSome @Etale) aW := by
  obtain ⟨cell, hcell⟩ := hcart.exists_lift_isEquivalence
  let e : StackInGroupoids.Hom (schemeStack U_W) (twoFibreProductStack q aV) :=
    TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} q aV aW
      (HodgeAtoms.schemeStackMap h) cell
  let f : StackInGroupoids.Hom (twoFibreProductStack q aV) 𝒲 :=
    TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} q aV
  have he : e.IsFiberwiseEquiv :=
    (StackInGroupoids.Hom.isFiberwiseEquiv_iff e).2 (fun b => hcell (op b))
  have hf : IsRepresentableWith (HoldsViaSome @Etale) f :=
    isRepresentableEtale_twoFiberProduct_fst haV 𝒲.isGroupoid q
  have hcomp := IsRepresentableWith.precomp_fiberwiseEquiv e he f hf
  exact isRepresentableWith_of_iso
    (TauCeti.Stack.twoFiberProduct.liftCompFst q aV aW
      (HodgeAtoms.schemeStackMap h) cell) hcomp

end HodgeAtoms.Stack

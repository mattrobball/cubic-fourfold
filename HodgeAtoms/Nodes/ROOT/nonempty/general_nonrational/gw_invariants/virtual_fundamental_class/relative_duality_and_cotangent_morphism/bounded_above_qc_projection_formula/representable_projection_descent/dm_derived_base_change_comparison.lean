module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.two_fibre_product_stack
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Invertible.Basic

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_derived_base_change_comparison_of_cell
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_etale_derived_pullback_coherence
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_two_fibre_products_public.twoFibreProductComm

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry MonoidalCategory TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

universe u w

namespace HodgeAtoms.Stack

attribute [local instance] derived_monoidal_structure derived_symmetric_monoidal_tensor
attribute [local instance] _root_.Child1
set_option synthInstance.maxSize 512
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

local notation "Oet" X => ringCatSheaf (structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X))

open Sheaf

/-- The right mate of the pullback comparison of the actual 2-fibre square. -/
@[blueprint "dm_derived_base_change_comparison"]
def dmDerivedBaseChangeComparison
    {X S T : StackInGroupoids.{u}}
    (f : StackInGroupoids.Hom X S) (g : StackInGroupoids.Hom T S)
    (hX : IsDeligneMumford X) (hS : IsDeligneMumford S) (hT : IsDeligneMumford T)
    (hP : IsDeligneMumford (twoFibreProductStack f g)) :=
  let P := twoFibreProductStack f g
  let p : StackInGroupoids.Hom P X := TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f g
  let q : StackInGroupoids.Hom P T := TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f g
  dmDerivedBaseChangeComparisonOfCell f g p q (twoFibreProductComm.{u, u + 1} f g) hX hS hP hT
    (dmEtaleDerivedPullbackCoherence.{u}.choose_spec.choose hS hT hP g q)
    (dmEtaleDerivedPullbackCoherence.{u}.choose_spec.choose hS hX hP f p)

end HodgeAtoms.Stack

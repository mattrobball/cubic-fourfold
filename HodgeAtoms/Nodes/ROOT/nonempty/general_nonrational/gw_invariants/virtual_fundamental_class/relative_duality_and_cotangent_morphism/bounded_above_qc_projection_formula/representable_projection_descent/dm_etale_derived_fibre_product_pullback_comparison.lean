module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.two_fibre_product_stack

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_etale_derived_pullback_coherence
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_two_fibre_products_public.twoFibreProductComm

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry MonoidalCategory TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

universe u w

namespace HodgeAtoms.Stack

set_option synthInstance.maxSize 512
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false


/-- Compare the two composite derived pullbacks along the two-fibre product,
using its commutation 2-isomorphism and the existing pullback comparison maps. -/
@[blueprint "dm_etale_derived_fibre_product_pullback_comparison"]
def dmEtaleDerivedFibreProductPullbackComparison
    {X S T : StackInGroupoids.{u}}
    (f : StackInGroupoids.Hom X S) (g : StackInGroupoids.Hom T S)
    (hX : IsDeligneMumford X) (hS : IsDeligneMumford S) (hT : IsDeligneMumford T)
    (hP : IsDeligneMumford (twoFibreProductStack f g)) :=
  let P := twoFibreProductStack f g
  let p : StackInGroupoids.Hom P X := TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f g
  let q : StackInGroupoids.Hom P T := TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f g
  (dmEtaleDerivedPullbackCoherence.{u}.choose_spec.choose hS hT hP g q).symm ≪≫
    (dmEtaleDerivedTwoMorphism hS hP (twoFibreProductComm.{u, u + 1} f g)).symm ≪≫
    dmEtaleDerivedPullbackCoherence.{u}.choose_spec.choose hS hX hP f p

end HodgeAtoms.Stack

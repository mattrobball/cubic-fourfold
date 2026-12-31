module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_fibre_product_is_dm
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.dm_derived_pullback_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.dm_derived_pullback_comparison_public.dmEtaleDerivedTwoMorphism
public import HodgeAtoms.Nodes.change.«6113a417b8fdb56890825452».chart_data_public.DifferentialStackModules
public import HodgeAtoms.Nodes.«def».stack_layer.relative_perfect_obstruction_theory_public.smallEtaleHasDerivedCategory
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.two_fibre_product_stack
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_two_fibre_products_public.twoFibreProductComm

@[expose] public noncomputable section

open CategoryTheory TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u

attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false

/-- Agreement of the two pullbacks of a morphism across the actual kernel-pair cell. -/
@[blueprint "dm_kernel_pair_arrow_equation"]
def DmKernelPairArrowEquation {P Z : StackInGroupoids.{u}} (q : StackInGroupoids.Hom P Z)
    (hP : IsDeligneMumford P) (hZ : IsDeligneMumford Z)
    {E K : DerivedCategory (DifferentialStackModules Z)}
    (w : (dmStackDerivedPullback q hZ hP).obj E ⟶ (dmStackDerivedPullback q hZ hP).obj K) : Prop :=
  let R := twoFibreProductStack q q
  let hR : IsDeligneMumford R := private_decl% (dmStackFibreProduct_isDeligneMumford q q hP hZ hP)
  let a : StackInGroupoids.Hom R P := TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} q q
  let b : StackInGroupoids.Hom R P := TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q q
  let θ := (dmDerivedPullbackCompIso q a hZ hP hR).symm ≪≫
    dmEtaleDerivedTwoMorphism hZ hR (twoFibreProductComm.{u, u + 1} q q) ≪≫
    dmDerivedPullbackCompIso q b hZ hP hR
  (dmStackDerivedPullback a hP hR).map w ≫ θ.hom.app K =
    θ.hom.app E ≫ (dmStackDerivedPullback b hP hR).map w

end HodgeAtoms

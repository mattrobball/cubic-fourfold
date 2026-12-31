module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.localized_trivial_action_betti_projective_space
public import HodgeAtoms.Nodes.Concepts.stack_flat_pullback_fundamental_class_from_class
public import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection
public import HodgeAtoms.Nodes.def.first_chern_operation_dm_stacks.stack_top_is_closed_substack.top
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.closed_substack_inverse_image_public.mem_inverseImage_iff

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

/-- Flat pullback along the second projection `P^n × Y → Y` of the fundamental rational Chow
class of `Y` is the fundamental rational Chow class of the product `P^n × Y`. -/
theorem rationalChowFlatPullback_projProduct_fundamentalClass
    {K : Type} [Field K] (n : ℕ)
    (Y : StackOver (Spec (CommRingCat.of K)))
    (hY : IsSeparatedDMFiniteType Y) (d : ℤ) :
    rationalChowFlatPullback
        (twoFibreProduct_dmFiniteType hY (baseStack_dm K) (projStack_dm K n)
          (StackOver.toBaseStackHom Y) (StackOver.toBaseStackHom (projStack K n)))
        hY
        (StackOver.twoFibreProductSnd (StackOver.toBaseStackHom (projStack K n))
          (StackOver.toBaseStackHom Y))
        (projProductPr_flat_pure K n Y hY).1 n
        (projProductPr_flat_pure K n Y hY).2 d
        (closedSubstackFundamentalChowClass Y hY (ClosedSubstack.top Y.X) d) =
      closedSubstackFundamentalChowClass
        (StackOver.twoFibreProduct (StackOver.toBaseStackHom (projStack K n))
          (StackOver.toBaseStackHom Y))
        (twoFibreProduct_dmFiniteType hY (baseStack_dm K) (projStack_dm K n)
          (StackOver.toBaseStackHom Y) (StackOver.toBaseStackHom (projStack K n)))
        (ClosedSubstack.top (StackOver.twoFibreProduct
          (StackOver.toBaseStackHom (projStack K n))
          (StackOver.toBaseStackHom Y)).X) (d + (n : ℤ)) := by
  have htop : (ClosedSubstack.top Y.X).inverseImage
      (StackOver.twoFibreProductSnd (StackOver.toBaseStackHom (projStack K n))
        (StackOver.toBaseStackHom Y)).hom =
      ClosedSubstack.top (StackOver.twoFibreProduct
        (StackOver.toBaseStackHom (projStack K n))
        (StackOver.toBaseStackHom Y)).X := by
    apply ClosedSubstack.ext
    apply congrArg Pseudofunctor.ObjectProperty.mk
    funext T x
    apply propext
    change ((ClosedSubstack.top Y.X).inverseImage
      (StackOver.twoFibreProductSnd (StackOver.toBaseStackHom (projStack K n))
        (StackOver.toBaseStackHom Y)).hom).objects.prop T x ↔
      (ClosedSubstack.top (StackOver.twoFibreProduct
        (StackOver.toBaseStackHom (projStack K n))
        (StackOver.toBaseStackHom Y)).X).objects.prop T x
    rw [ClosedSubstack.mem_inverseImage_iff]
    simp [ClosedSubstack.top_objects_prop]
  exact (rationalChowFlatPullback_closedSubstackFundamentalChowClass (r := n) (d := d)
      (twoFibreProduct_dmFiniteType hY (baseStack_dm K) (projStack_dm K n)
        (StackOver.toBaseStackHom Y) (StackOver.toBaseStackHom (projStack K n)))
      hY
      (StackOver.twoFibreProductSnd (StackOver.toBaseStackHom (projStack K n))
        (StackOver.toBaseStackHom Y))
      (projProductPr_flat_pure K n Y hY).1
      (projProductPr_flat_pure K n Y hY).2 (ClosedSubstack.top Y.X)).trans
    (congrArg (fun D => closedSubstackFundamentalChowClass
      (StackOver.twoFibreProduct (StackOver.toBaseStackHom (projStack K n))
        (StackOver.toBaseStackHom Y))
      (twoFibreProduct_dmFiniteType hY (baseStack_dm K) (projStack_dm K n)
        (StackOver.toBaseStackHom Y) (StackOver.toBaseStackHom (projStack K n)))
      D (d + (n : ℤ))) htop)

end HodgeAtoms.Stack

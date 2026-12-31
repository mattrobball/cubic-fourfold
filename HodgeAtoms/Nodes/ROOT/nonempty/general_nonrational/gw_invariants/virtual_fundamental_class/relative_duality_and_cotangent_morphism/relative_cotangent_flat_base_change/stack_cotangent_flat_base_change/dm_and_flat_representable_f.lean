module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.deligne_mumford_stack
public import HodgeAtoms.Nodes.«def».stack_layer.users.flat_pullback.native_flat_morphism_public.IsFlatMorphismDMStacks
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.etale_quotient_chart.representable_precomp
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.is_representable_with_of_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.two_fibre_product_snd_is_representable_with_smooth
import TauCeti.AlgebraicGeometry.Stack.TwoFiberProduct

public noncomputable section

namespace HodgeAtoms

open CategoryTheory Opposite TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

set_option backward.isDefEq.respectTransparency false in
/-- Under a 2-cartesian base change, if the original morphism `f` is representable by algebraic spaces then its base change `f'` is too. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.stack_cotangent_flat_base_change.stack_cotangent_flat_base_change_dm_and_flat_representable_f"]
theorem stackCotangentFlatBaseChange_dm_and_flat_representable_f
    {X S X' S' : StackInGroupoids.{u}}
    (f : X.toSchPseudofunctor ⟶ S.toSchPseudofunctor)
    (f' : X'.toSchPseudofunctor ⟶ S'.toSchPseudofunctor)
    (h : S'.toSchPseudofunctor ⟶ S.toSchPseudofunctor)
    (h' : X'.toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (comm : h' ≫ f ≅ f' ≫ h)
    (hcart : ∀ T : AlgebraicGeometry.Scheme.{u},
      ((CategoryTheory.Limits.CategoricalPullback.CatCommSqOver.toFunctorToCategoricalPullback
        (f.app ⟨op T⟩).toFunctor (h.app ⟨op T⟩).toFunctor
        (X'.toSchPseudofunctor.obj ⟨op T⟩)).obj
        ({ fst := (h'.app ⟨op T⟩).toFunctor
           snd := (f'.app ⟨op T⟩).toFunctor
           iso := Cat.Hom.toNatIso
             { hom := comm.hom.as.app ⟨op T⟩
               inv := comm.inv.as.app ⟨op T⟩
               hom_inv_id := congrArg (fun m => m.as.app ⟨op T⟩) comm.hom_inv_id
               inv_hom_id := congrArg (fun m => m.as.app ⟨op T⟩) comm.inv_hom_id } } :
          CategoryTheory.Limits.CategoricalPullback.CatCommSqOver
            (f.app ⟨op T⟩).toFunctor (h.app ⟨op T⟩).toFunctor
            (X'.toSchPseudofunctor.obj ⟨op T⟩))).IsEquivalence) :
    IsRepresentableWith (fun _ _ _ => True) f → IsRepresentableWith (fun _ _ _ => True) f' := by
  intro hf
  let Z : StackInGroupoids.{u} := StackInGroupoids.twoFiberProduct f h
  let ℓ : StackInGroupoids.Hom X' Z :=
    TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} f h h' f' comm
  have he : StackInGroupoids.Hom.IsFiberwiseEquiv ℓ := by
    refine (StackInGroupoids.Hom.isFiberwiseEquiv_iff ℓ).mpr fun T ↦ ?_
    unfold ℓ
    rw [TauCeti.Stack.twoFiberProduct.lift_app_toFunctor]
    exact hcart T
  have hsnd : IsRepresentableWith (fun _ _ _ => True)
      (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f h) :=
    twoFibreProductSnd_isRepresentableWith f h hf
  exact isRepresentableWith_of_iso
    (TauCeti.Stack.twoFiberProduct.liftCompSnd.{u + 1, u} f h h' f' comm)
    (IsRepresentableWith.precomp_fiberwiseEquiv ℓ he
      (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f h) hsnd)

end HodgeAtoms

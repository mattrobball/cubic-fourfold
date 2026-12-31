module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.deligne_mumford_stack
public import HodgeAtoms.Nodes.«def».stack_layer.users.flat_pullback.native_flat_morphism_public.IsFlatMorphismDMStacks
import HodgeAtoms.Nodes.«def».stack_layer.space_rep_first_projection.two_fibre_product_fst_is_representable_with
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.etale_quotient_chart.representable_precomp
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.is_representable_with_of_iso
import TauCeti.AlgebraicGeometry.Stack.TwoFiberProduct

public noncomputable section

namespace HodgeAtoms

open CategoryTheory Opposite TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

set_option backward.isDefEq.respectTransparency false in
/-- Under a 2-cartesian base change, if the base morphism `h` is representable by algebraic spaces then its base change `h'` is too. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.stack_cotangent_flat_base_change.stack_cotangent_flat_base_change_dm_and_flat_representable_h"]
theorem stackCotangentFlatBaseChange_dm_and_flat_representable_h
    {X S X' S' : StackInGroupoids.{u}}
    (f : X.toSchPseudofunctor ⟶ S.toSchPseudofunctor)
    (f' : X'.toSchPseudofunctor ⟶ S'.toSchPseudofunctor)
    (h : S'.toSchPseudofunctor ⟶ S.toSchPseudofunctor)
    (hrep : IsRepresentableWith (fun _ _ _ => True) h)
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
    IsRepresentableWith (fun _ _ _ => True) h' := by
  let Z : StackInGroupoids.{u} := StackInGroupoids.twoFiberProduct f h
  let e : X'.toSchPseudofunctor ⟶ Z.toSchPseudofunctor :=
    TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} f h h' f' comm
  have hfst : IsRepresentableWith (fun _ _ _ => True)
      (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f h) :=
    twoFiberProductFst_isRepresentableWith_gen f h X.isGroupoid S'.isGroupoid hrep
  have he : StackInGroupoids.Hom.IsFiberwiseEquiv e := by
    rw [StackInGroupoids.Hom.isFiberwiseEquiv_iff]
    intro T
    have hc := hcart T
    show ((TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} f h h' f' comm).app
      ⟨op T⟩).toFunctor.IsEquivalence
    rw [TauCeti.Stack.twoFiberProduct.lift_app_toFunctor]
    exact hc
  have hcomp := IsRepresentableWith.precomp_fiberwiseEquiv e he
    (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f h) hfst
  exact isRepresentableWith_of_iso
    (TauCeti.Stack.twoFiberProduct.liftCompFst.{u + 1, u} f h h' f' comm) hcomp

end HodgeAtoms

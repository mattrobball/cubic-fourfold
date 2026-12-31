module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.deligne_mumford_stack
public import HodgeAtoms.Nodes.«def».stack_layer.users.flat_pullback.native_flat_morphism_public.IsFlatMorphismDMStacks
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.stack_cotangent_flat_base_change.dm_and_flat_dm
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.stack_cotangent_flat_base_change.dm_and_flat_representable_f
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.stack_cotangent_flat_base_change.dm_and_flat_representable_h
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.stack_cotangent_flat_base_change.dm_and_flat_flat

@[expose] public noncomputable section

namespace HodgeAtoms

open CategoryTheory Opposite TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

set_option backward.isDefEq.respectTransparency false in
/-- Under a flat representable 2-cartesian base change, the new source is
Deligne–Mumford, the projection to the original source is representable by
algebraic spaces and flat, and representability of the original map passes to
its base change. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.stack_cotangent_flat_base_change.stack_cotangent_flat_base_change_dm_and_flat"]
theorem stackCotangentFlatBaseChange_dm_and_flat
    {X S X' S' : StackInGroupoids.{u}}
    (hX : IsDeligneMumford X)
    (hS : IsAlgebraicStack S) (hS' : IsAlgebraicStack S')
    (f : X.toSchPseudofunctor ⟶ S.toSchPseudofunctor)
    (f' : X'.toSchPseudofunctor ⟶ S'.toSchPseudofunctor)
    (h : S'.toSchPseudofunctor ⟶ S.toSchPseudofunctor)
    (hrep : IsRepresentableWith (fun _ _ _ => True) h)
    (h' : X'.toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (comm : h' ≫ f ≅ f' ≫ h)
    (hflat : IsFlatMorphismDMStacks h ∨ IsRepresentableWith (HoldsViaSome @AlgebraicGeometry.Flat) h)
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
    ∃ (hX' : IsDeligneMumford X'),
      (IsRepresentableWith (fun _ _ _ => True) f → IsRepresentableWith (fun _ _ _ => True) f') ∧
      IsRepresentableWith (fun _ _ _ => True) h' ∧ IsFlatMorphismDMStacks h' := by
  exact ⟨stackCotangentFlatBaseChange_dm_and_flat_dm hX hS hS' f f' h hrep h' comm hcart,
    fun hf => stackCotangentFlatBaseChange_dm_and_flat_representable_f f f' h h' comm hcart hf,
    stackCotangentFlatBaseChange_dm_and_flat_representable_h f f' h hrep h' comm hcart,
    stackCotangentFlatBaseChange_dm_and_flat_flat hX hS hS' f f' h hrep h' comm hflat hcart⟩

end HodgeAtoms

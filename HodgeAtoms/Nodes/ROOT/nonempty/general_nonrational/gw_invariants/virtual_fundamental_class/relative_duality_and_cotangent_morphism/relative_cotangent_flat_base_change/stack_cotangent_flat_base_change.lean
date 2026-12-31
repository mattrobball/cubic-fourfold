module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.stack_cotangent_flat_base_change.dm_and_flat
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.stack_cotangent_flat_base_change.comparison_iso
public import HodgeAtoms.Nodes.«def».stack_layer.users.flat_pullback.native_flat_morphism_public.IsFlatMorphismDMStacks

@[expose] public noncomputable section

namespace HodgeAtoms

open CategoryTheory Opposite TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

local notation "EtaleRing" X:arg =>
  ringCatSheaf (structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X))

/-- Under a flat representable 2-cartesian base change,
the new source is Deligne–Mumford and the projection to the original source is
representable and flat. Representability of the original map also passes to its
base change. The canonical comparison of the full relative cotangent complexes
(for any compatible presentations and derived localizations, with no
perfectness, truncation or finite-presentation hypothesis) is an isomorphism. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.stack_cotangent_flat_base_change"]
theorem stackCotangentFlatBaseChange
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
      IsRepresentableWith (fun _ _ _ => True) h' ∧ IsFlatMorphismDMStacks h' ∧
        ∀ (A : RelativeDmCotangentPresentation f) (A' : RelativeDmCotangentPresentation f')
          (locX : HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (EtaleRing X)))
          (locX' : HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (EtaleRing X'))),
          IsIso (@RelativeDmCotangentDescent X S X' S' hX hX' hS hS' f f'
            h' h comm A A' locX locX').val := by
  -- The Deligne–Mumford structure of the base change, its projection and the flatness.
  obtain ⟨hX', hrep', hh'rep, hh'flat⟩ := stackCotangentFlatBaseChange_dm_and_flat
    hX hS hS' f f' h hrep h' comm hflat hcart
  refine ⟨hX', hrep', hh'rep, hh'flat, ?_⟩
  -- The cotangent comparison is invertible for every compatible presentation.
  intro A A' locX locX'
  exact stackCotangentFlatBaseChange_comparison_iso
    hX hX' hS hS' f f' h hrep h' comm hflat hcart A A' locX locX'

end HodgeAtoms

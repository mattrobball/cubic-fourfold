module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_common_refinement.relativeDmCotangentCommonRefinement_flatCartesian
public import HodgeAtoms.Nodes.«def».stack_layer.deligne_mumford_stack
public import HodgeAtoms.Nodes.«def».stack_layer.users.flat_pullback.native_flat_morphism_public.IsFlatMorphismDMStacks

@[expose] public section

namespace HodgeAtoms.Stack

open AlgebraicGeometry CategoryTheory CategoryTheory.Bicategory TauCeti.AlgebraicGeometry
open Opposite
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

set_option backward.isDefEq.respectTransparency false in
/-- The first leg of the common refinement over a flat representable 2-cartesian
square has flat base map, and the induced map from the source scheme of the common
refinement to the Cartesian pullback of the first presentation's chart map along
that base map is étale. -/
@[blueprint "relative_dm_cotangent_flat_first_leg"]
theorem relativeDmCotangentFlatBaseChange_firstLegFlatEtale
    {X S X' S' : StackInGroupoids.{u}}
    (hX : IsDeligneMumford X) (hX' : IsDeligneMumford X')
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
            (X'.toSchPseudofunctor.obj ⟨op T⟩))).IsEquivalence)
    (A : RelativeDmCotangentPresentation f)
    (A' : RelativeDmCotangentPresentation f') :
    let H := relativeDmCotangentCommonRefinement_flatCartesian A A' h' h comm hrep hflat hcart
    let B := H.choose
    let P := H.choose_spec.choose
    AlgebraicGeometry.Flat P.baseMap ∧
      AlgebraicGeometry.Etale (CategoryTheory.Limits.pullback.lift P.sourceMap B.chartMap P.chartsComm) := by
  let H := relativeDmCotangentCommonRefinement_flatCartesian A A' h' h comm hrep hflat hcart
  exact ⟨H.choose_spec.choose_spec.choose_spec.1,
    H.choose_spec.choose_spec.choose_spec.2.1⟩

end HodgeAtoms.Stack

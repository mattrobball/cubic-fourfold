module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_chart_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_total_test
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_flat_total_base_change
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.base_change.api
public import HodgeAtoms.Nodes.«def».stack_layer.users.flat_pullback.native_flat_morphism_public.IsFlatMorphismDMStacks

@[expose] public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Limits Bicategory TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

local notation "EtaleRing" X:max =>
  ringCatSheaf (structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X))

set_option backward.isDefEq.respectTransparency false in
/-- For a compatible presentation square over a flat representable 2-Cartesian
square of stacks, whose base map is flat and whose induced map to the Cartesian
pullback of the source chart map is étale, the descended cotangent comparison
is invertible. -/
@[blueprint "relative_dm_cotangent_flat_map_isIso"]
theorem relativeDmCotangentFlatMap_isIso
    {X S X' S' : StackInGroupoids.{u}}
    {f : X.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
    {f' : X'.toSchPseudofunctor ⟶ S'.toSchPseudofunctor}
    {A : RelativeDmCotangentPresentation f} {A' : RelativeDmCotangentPresentation f'}
    {g : X'.toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    {h : S'.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
    {e : g ≫ f ≅ f' ≫ h}
    (hrep : IsRepresentableWith (fun _ _ _ => True) h)
    (hflat : IsFlatMorphismDMStacks h ∨
      IsRepresentableWith (HoldsViaSome @AlgebraicGeometry.Flat) h)
    (hcart : ∀ T : AlgebraicGeometry.Scheme.{u},
      ((CategoryTheory.Limits.CategoricalPullback.CatCommSqOver.toFunctorToCategoricalPullback
        (f.app ⟨Opposite.op T⟩).toFunctor (h.app ⟨Opposite.op T⟩).toFunctor
        (X'.toSchPseudofunctor.obj ⟨Opposite.op T⟩)).obj
        ({ fst := (g.app ⟨Opposite.op T⟩).toFunctor
           snd := (f'.app ⟨Opposite.op T⟩).toFunctor
           iso := Cat.Hom.toNatIso
             { hom := e.hom.as.app ⟨Opposite.op T⟩
               inv := e.inv.as.app ⟨Opposite.op T⟩
               hom_inv_id := congrArg (fun m => m.as.app ⟨Opposite.op T⟩) e.hom_inv_id
               inv_hom_id := congrArg (fun m => m.as.app ⟨Opposite.op T⟩) e.inv_hom_id } } :
          CategoryTheory.Limits.CategoricalPullback.CatCommSqOver
            (f.app ⟨Opposite.op T⟩).toFunctor (h.app ⟨Opposite.op T⟩).toFunctor
            (X'.toSchPseudofunctor.obj ⟨Opposite.op T⟩))).IsEquivalence)
    (P : RelativeDmCotangentPresentationMap A A' g h e)
    (hEtale : AlgebraicGeometry.Etale
      (pullback.lift P.sourceMap A'.chartMap P.chartsComm))
    [AlgebraicGeometry.Flat P.baseMap]
    (hX : IsDeligneMumford X) (hX' : IsDeligneMumford X')
    (hS : IsAlgebraicStack S) (hS' : IsAlgebraicStack S')
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (EtaleRing X))]
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (EtaleRing X'))] :
    IsIso (P.cotangentMap hX hX' hS hS') :=
  P.cotangentMap_isIso_of_totalBaseChangeIsIso hX hX' hS hS'
    (relativeDmCotangentFlatTotalBaseChange_isIso hrep hflat
      (HodgeAtoms.IsTwoCartesianWithCell.of_square
        { isGroupoidValued_source := X.isGroupoid
          isGroupoidValued_target := S.isGroupoid
          isGroupoidValued_base := S'.isGroupoid
          apex := X'.toSchPseudofunctor
          fst := g
          snd := f'
          comm := e
          isEquivalence := fun b => by
            cases b with
            | op T =>
              have hiso : Pseudofunctor.StrongTrans.isoApp e ⟨Opposite.op T⟩ =
                  { hom := e.hom.as.app ⟨Opposite.op T⟩
                    inv := e.inv.as.app ⟨Opposite.op T⟩
                    hom_inv_id := congrArg (fun m => m.as.app ⟨Opposite.op T⟩) e.hom_inv_id
                    inv_hom_id := congrArg (fun m => m.as.app ⟨Opposite.op T⟩) e.inv_hom_id } :=
                Iso.ext (Pseudofunctor.StrongTrans.isoApp_hom e ⟨Opposite.op T⟩)
              simpa [hiso] using hcart T }
        rfl HEq.rfl HEq.rfl HEq.rfl)
      P hEtale hX hX' hS hS')

end HodgeAtoms.Stack

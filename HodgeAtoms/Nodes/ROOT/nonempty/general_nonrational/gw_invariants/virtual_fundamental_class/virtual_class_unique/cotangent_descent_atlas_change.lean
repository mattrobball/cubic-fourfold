module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.dm_cotangent_comparison_change_source
public import HodgeAtoms.Nodes.Concepts.dm_cotangent_comparison_change_target

public noncomputable section

open CategoryTheory CategoryTheory.Bicategory AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- For a general 2-commutative square of stacks, changing BOTH relative cotangent
presentations (the source presentation on the left and the target presentation on the right)
conjugates the descended cotangent comparison by the derived pullback of the source
identity-square isomorphism and the target identity-square isomorphism. -/
@[blueprint "HodgeAtoms.Stack.relativeDmCotangentDescent_atlas_change"]
theorem relativeDmCotangentDescent_atlas_change
    {X S X' S' : StackInGroupoids.{u}}
    {f : X.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
    {f' : X'.toSchPseudofunctor ⟶ S'.toSchPseudofunctor}
    (hX : IsDeligneMumford X) (hX' : IsDeligneMumford X')
    (hS : IsAlgebraicStack S) (hS' : IsAlgebraicStack S')
    (g : X'.toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (h : S'.toSchPseudofunctor ⟶ S.toSchPseudofunctor)
    (e : g ≫ f ≅ f' ≫ h)
    (A B : RelativeDmCotangentPresentation f)
    (A' B' : RelativeDmCotangentPresentation f')
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1}
      (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)))]
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1}
      (ringCatSheaf (structureSheafCommRing X'.toSchPseudofunctor)))] :
    (RelativeDmCotangentDescent hX hX' hS hS' f f' g h e A A').val ≫
      (dmCotangentIdentitySquareIso hX' hS' f' A' B').hom =
    (dmStackDerivedPullback g hX hX').map
      (dmCotangentIdentitySquareIso hX hS f A B).hom ≫
      (RelativeDmCotangentDescent hX hX' hS hS' f f' g h e B B').val := by
  calc
    (RelativeDmCotangentDescent hX hX' hS hS' f f' g h e A A').val ≫
        (dmCotangentIdentitySquareIso hX' hS' f' A' B').hom
      = ((dmStackDerivedPullback g hX hX').map
            (dmCotangentIdentitySquareIso hX hS f A B).hom ≫
          (RelativeDmCotangentDescent hX hX' hS hS' f f' g h e B A').val) ≫
        (dmCotangentIdentitySquareIso hX' hS' f' A' B').hom := by
        rw [dmCotangentComparisonChangeSource hX hX' hS hS' g h e A B A']
    _ = (dmStackDerivedPullback g hX hX').map
          (dmCotangentIdentitySquareIso hX hS f A B).hom ≫
        ((RelativeDmCotangentDescent hX hX' hS hS' f f' g h e B A').val ≫
          (dmCotangentIdentitySquareIso hX' hS' f' A' B').hom) := by
        rw [Category.assoc]
    _ = (dmStackDerivedPullback g hX hX').map
          (dmCotangentIdentitySquareIso hX hS f A B).hom ≫
        (RelativeDmCotangentDescent hX hX' hS hS' f f' g h e B B').val := by
        rw [dmCotangentComparisonChangeTarget hX hX' hS hS' g h e B A' B']

end HodgeAtoms.Stack

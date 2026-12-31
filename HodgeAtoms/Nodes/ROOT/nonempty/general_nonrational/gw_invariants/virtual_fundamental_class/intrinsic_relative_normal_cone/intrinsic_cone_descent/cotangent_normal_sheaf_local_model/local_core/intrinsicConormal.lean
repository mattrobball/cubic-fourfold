module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.dm_cotangent_comparison_change_source
public import HodgeAtoms.Nodes.Concepts.dm_cotangent_comparison_change_target
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.virtual_class_unique.cotangent_descent_atlas_change
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting

public noncomputable section

open CategoryTheory CategoryTheory.Bicategory AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack.CotangentLocal

universe u

/-- Compatibility of conormal maps with a presentation map descends to the intrinsic
cotangent square after changing both presentations. -/
theorem intrinsicConormalSquare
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
      (ringCatSheaf (structureSheafCommRing X'.toSchPseudofunctor)))]
    (H : RelativeDmCotangentPresentationMap B B' g h e)
    {P : DerivedCategory (SheafOfModules.{u + 1}
      (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)))}
    {Q : DerivedCategory (SheafOfModules.{u + 1}
      (ringCatSheaf (structureSheafCommRing X'.toSchPseudofunctor)))}
    (k : (dmStackDerivedPullback g hX hX').obj P ⟶ Q)
    (χ : A.cotangentObject hX hS ⟶ P) (χ' : A'.cotangentObject hX' hS' ⟶ Q)
    (c : B.cotangentObject hX hS ⟶ P) (c' : B'.cotangentObject hX' hS' ⟶ Q)
    (hc : (dmCotangentIdentitySquareIso hX hS f A B).hom ≫ c = χ)
    (hc' : (dmCotangentIdentitySquareIso hX' hS' f' A' B').hom ≫ c' = χ')
    (hs : (dmStackDerivedPullback g hX hX').map c ≫ k = H.cotangentMap hX hX' hS hS' ≫ c') :
    (dmStackDerivedPullback g hX hX').map χ ≫ k =
      (RelativeDmCotangentDescent hX hX' hS hS' f f' g h e A A').val ≫ χ' := by
  have hm := (relativeDmCotangent_pasting hX hX' hX' hS hS' hS' g h (𝟙 _) (𝟙 _)
    e ((Bicategory.leftUnitor (B := SchPseudofunctor.{u}) f').trans
      (Bicategory.rightUnitor (B := SchPseudofunctor.{u}) f').symm) B B' B').2.2 H
  have ha := relativeDmCotangentDescent_atlas_change hX hX' hS hS' g h e A B A' B'
  rw [← hc, ← hc', CategoryTheory.Functor.map_comp, Category.assoc, hs, ← hm,
    ← Category.assoc, ← ha, Category.assoc]

end HodgeAtoms.Stack.CotangentLocal

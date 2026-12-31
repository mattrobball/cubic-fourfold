module
public import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.rank_one.absolute_truncated.restricted_trunc_intertwines
public import HodgeAtoms.Nodes.Concepts.dm_derived_pullback_square_of_two_cell
public meta import HodgeAtoms.Blueprint.Attr

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped MonObj Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false

/-- Changing the projection in a truncated pullback square by an isomorphism transports the
arrow by the inverse comparison on the source. -/
theorem dmTruncatedPullback_change_projection {X Y : StackInGroupoids.{0}}
    (g a : StackInGroupoids.Hom Y X) (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y)
    (e : @Iso (Y.toSchPseudofunctor ⟶ X.toSchPseudofunctor)
      Pseudofunctor.StrongTrans.homCategory a g)
    {E L : DerivedCategory (DifferentialStackModules X)}
    (φ : E ⟶ (DerivedCategory.TStructure.t.truncGE (-1)).obj L)
    {M : DerivedCategory (DifferentialStackModules Y)}
    (c : (dmStackDerivedPullback g hX hY).obj L ⟶ M)
    (c' : (dmStackDerivedPullback a hX hY).obj L ⟶ M)
    (h : (dmEtaleDerivedTwoMorphism hX hY e).hom.app L ≫ c = c') :
    dmTruncatedPullback g hX hY φ ≫ (DerivedCategory.TStructure.t.truncGE (-1)).map c =
      (dmEtaleDerivedTwoMorphism hX hY e).inv.app E ≫ dmTruncatedPullback a hX hY φ ≫
        (DerivedCategory.TStructure.t.truncGE (-1)).map c' := by
  let t := dmEtaleDerivedTwoMorphism hX hY e
  have hφ := dmTruncatedPullback_intertwines_trunc a g hX hY φ (t.app E) (t.app L)
    (t.hom.app _) (t.hom.naturality φ) (t.hom.naturality _)
  simp only [Iso.app_hom, t] at hφ
  subst c'
  rw [Functor.map_comp, ← Category.assoc (dmTruncatedPullback a hX hY φ), hφ]
  simp only [Category.assoc, Iso.inv_hom_id_app_assoc]

end HodgeAtoms

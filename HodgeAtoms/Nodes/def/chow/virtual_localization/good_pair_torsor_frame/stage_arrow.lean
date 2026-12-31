module
public import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.rank_one.truncated_theory

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped MonObj Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

attribute [local instance] smallEtaleHasDerivedCategory

/-- The projection to the truncation can be moved through a comparison downstairs. -/
theorem dmTruncatedPullback_stage {X Y : StackInGroupoids.{0}}
    (g : StackInGroupoids.Hom Y X) (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y)
    {E L : DerivedCategory (DifferentialStackModules X)} (φ : E ⟶ L)
    {M : DerivedCategory (DifferentialStackModules Y)}
    (c : (dmStackDerivedPullback g hX hY).obj L ⟶ M) :
    dmTruncatedPullback g hX hY (φ ≫ (DerivedCategory.TStructure.t.truncGEπ (-1)).app L) ≫
        (DerivedCategory.TStructure.t.truncGE (-1)).map c =
      (dmStackDerivedPullback g hX hY).map φ ≫ c ≫
        (DerivedCategory.TStructure.t.truncGEπ (-1)).app M := by
  rw [dmTruncatedPullback_comp_truncGEπ, Category.assoc, ← NatTrans.naturality, Functor.id_map]

/-- Modifications into a scheme stack are determined on each test by the discrete target. -/
theorem stackHomToScheme_ext {X : StackInGroupoids.{0}} {T : Scheme.{0}}
    {f g : X.toSchPseudofunctor ⟶ (schemeStack T).toSchPseudofunctor}
    (α β : f ≅ g) : α = β := by
  apply Iso.ext
  apply Pseudofunctor.StrongTrans.homCategory.ext
  intro b
  apply Cat.Hom₂.ext
  apply NatTrans.ext
  funext x
  exact Discrete.hom_eq (X := ((f.app b).toFunctor.obj x).down)
    (Y := ((g.app b).toFunctor.obj x).down)

end HodgeAtoms

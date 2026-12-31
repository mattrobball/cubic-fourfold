module

public import HodgeAtoms.Nodes.Concepts.equivariant_perfect_obstruction_theory_public.E
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.truncated_equivariant_obstruction_theory_public.dmTruncation
import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.rank_one.truncated_theory

/-!
# Truncating a commutative square of pulled back obstruction arrows
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped MonObj Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u

attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false

/-- If a morphism to a full complex is computed by the pullback of `φ`, then its composite with the
truncation map is computed by the truncated pullback of `φ` followed by the truncation map. -/
theorem truncatedPullback_square {X Y : StackInGroupoids.{u}}
    (g : StackInGroupoids.Hom Y X) (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y)
    {E L : DerivedCategory (DifferentialStackModules X)} (φ : E ⟶ L)
    {A B N : DerivedCategory (DifferentialStackModules Y)} (a : A ⟶ B) (b : B ⟶ N)
    (j : A ⟶ (dmStackDerivedPullback g hX hY).obj E)
    (c : (dmStackDerivedPullback g hX hY).obj L ⟶ N)
    (h : a ≫ b = j ≫ (dmStackDerivedPullback g hX hY).map φ ≫ c) :
    a ≫ b ≫ (DerivedCategory.TStructure.t.truncGEπ (-1)).app N =
      j ≫ dmTruncatedPullback g hX hY
          (φ ≫ (DerivedCategory.TStructure.t.truncGEπ (-1)).app L) ≫
        (DerivedCategory.TStructure.t.truncGE (-1)).map c := by
  rw [dmTruncatedPullback_comp_truncGEπ, Category.assoc]
  refine (Category.assoc _ _ _).symm.trans ?_
  refine (congrArg (· ≫ (DerivedCategory.TStructure.t.truncGEπ (-1)).app N) h).trans ?_
  refine (Category.assoc _ _ _).trans (congrArg (j ≫ ·) ?_)
  refine (Category.assoc _ _ _).trans (congrArg ((dmStackDerivedPullback g hX hY).map φ ≫ ·) ?_)
  exact (DerivedCategory.TStructure.t.truncGEπ (-1)).naturality c

/-- If a morphism to a full cotangent complex is computed by the pullback of the obstruction arrow of an
equivariant obstruction theory, then its truncation is computed by the pullback of the truncated arrow. -/
theorem truncatedPullback_square_phi {S : Scheme.{u}} {G : Over S} [GrpObj G] {X Y : StackOver S}
    {f : StackInGroupoids.Hom X.X Y.X}
    {actX : DmStackGroupAction (S := S) (G := G) X.X X.toBase}
    {actY : DmStackGroupAction (S := S) (G := G) Y.X Y.toBase}
    {m : EquivariantDmStackMorphism X.X Y.X X.toBase Y.toBase f actX actY}
    {hX : IsDeligneMumford X.X} {hY : IsAlgebraicStack Y.X}
    {hGX : IsDeligneMumford (groupSchemeActionProduct G X).X}
    {hGY : IsAlgebraicStack (groupSchemeActionProduct G Y).X} {hFlat : Flat G.hom}
    (E : EquivariantPerfectObstructionTheory m hX hY hGX hGY hFlat)
    {P : StackInGroupoids.{u}} (g : StackInGroupoids.Hom P X.X) (hP : IsDeligneMumford P)
    {A B N : DerivedCategory (DifferentialStackModules P)} (a : A ⟶ B) (b : B ⟶ N)
    (j : A ⟶ (dmStackDerivedPullback g hX hP).obj E.E)
    (c : (dmStackDerivedPullback g hX hP).obj (E.underlying.presentation.cotangentObject hX hY) ⟶ N)
    (h : a ≫ b = j ≫ (dmStackDerivedPullback g hX hP).map E.underlying.morphism ≫ c) :
    a ≫ b ≫ (DerivedCategory.TStructure.t.truncGEπ (-1)).app N =
      j ≫ dmTruncatedPullback g hX hP E.phi ≫ (DerivedCategory.TStructure.t.truncGE (-1)).map c :=
  truncatedPullback_square g hX hP E.underlying.morphism a b j c h

end HodgeAtoms

module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.truncated_equivariant_obstruction_theory
import HodgeAtoms.Nodes.«def».chow.virtual_localization.truncated_equivariant_obstruction_theory.api
import TauCeti.Algebra.Homology.DerivedCategory.TStructure

public section

open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u

attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
set_option quotPrecheck false

/-- The canonical morphism from the truncation `τ≥-1 L_{X/S}` to the differentials in degree
zero is an isomorphism on cohomology in degree zero. -/
theorem isIso_homologyFunctor_zero_dmTruncationDesc {S : Scheme.{u}} {X : StackOver S}
    (hX : IsDeligneMumford X.X) (A : RelativeDmCotangentPresentation X.toBase) :
    IsIso ((DerivedCategory.homologyFunctor _ 0).map
      (existsUnique_dmTruncation_desc (dmCotangentToDifferentials hX A)).exists.choose) := by
  have hspec := ((existsUnique_dmTruncation_desc
    (dmCotangentToDifferentials hX A)).exists.choose_spec)
  haveI hπ : IsIso ((DerivedCategory.homologyFunctor _ 0).map
      ((DerivedCategory.TStructure.t.truncGEπ (-1)).app
        (A.cotangentObject hX (schemeStack_isDeligneMumford S).isAlgebraicStack))) :=
    DerivedCategory.isIso_homologyFunctor_map_truncGEπ_app
      (A.cotangentObject hX (schemeStack_isDeligneMumford S).isAlgebraicStack)
      (q := 0) (n := -1) (by decide)
  haveI hcomp : IsIso ((DerivedCategory.homologyFunctor _ 0).map
        ((DerivedCategory.TStructure.t.truncGEπ (-1)).app
          (A.cotangentObject hX (schemeStack_isDeligneMumford S).isAlgebraicStack)) ≫
      (DerivedCategory.homologyFunctor _ 0).map
        (existsUnique_dmTruncation_desc
          (dmCotangentToDifferentials hX A)).exists.choose) := by
    rw [← Functor.map_comp, hspec]
    exact isIso_homologyFunctor_zero_dmCotangentToDifferentials hX A
  exact @IsIso.of_isIso_comp_left _ _ _ _ _
    ((DerivedCategory.homologyFunctor _ 0).map
      ((DerivedCategory.TStructure.t.truncGEπ (-1)).app
        (A.cotangentObject hX (schemeStack_isDeligneMumford S).isAlgebraicStack)))
    ((DerivedCategory.homologyFunctor _ 0).map
      (existsUnique_dmTruncation_desc (dmCotangentToDifferentials hX A)).exists.choose)
    hπ hcomp

end HodgeAtoms

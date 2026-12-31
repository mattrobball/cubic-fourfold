module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.truncated_equivariant_obstruction_theory_public.dmTruncation
import HodgeAtoms.Nodes.«def».chow.virtual_localization.truncated_equivariant_obstruction_theory_public.dmTruncation.api
import HodgeAtoms.Nodes.Concepts.dm_derived_pullback_truncated_projection

/-!
# Intertwining for the truncated pullback of an arrow to a truncation
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans MonObj

namespace HodgeAtoms

universe u

attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false

/-- If a morphism to a truncation intertwines two isomorphisms between pullbacks, so does its
truncated pullback. -/
theorem dmTruncatedPullback_intertwines_trunc {X Y : StackInGroupoids.{u}}
    (g a : StackInGroupoids.Hom Y X) (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y)
    {E L : DerivedCategory (DifferentialStackModules X)}
    (φ : E ⟶ (DerivedCategory.TStructure.t.truncGE (-1)).obj L)
    (dE : (dmStackDerivedPullback g hX hY).obj E ≅ (dmStackDerivedPullback a hX hY).obj E)
    (dL : (dmStackDerivedPullback g hX hY).obj L ≅ (dmStackDerivedPullback a hX hY).obj L)
    (ψ : (dmStackDerivedPullback g hX hY).obj
        ((DerivedCategory.TStructure.t.truncGE (-1)).obj L) ⟶
      (dmStackDerivedPullback a hX hY).obj
        ((DerivedCategory.TStructure.t.truncGE (-1)).obj L))
    (h : (dmStackDerivedPullback g hX hY).map φ ≫ ψ =
      dE.hom ≫ (dmStackDerivedPullback a hX hY).map φ)
    (hψ : (dmStackDerivedPullback g hX hY).map
        ((DerivedCategory.TStructure.t.truncGEπ (-1)).app L) ≫ ψ =
      dL.hom ≫ (dmStackDerivedPullback a hX hY).map
        ((DerivedCategory.TStructure.t.truncGEπ (-1)).app L)) :
    dmTruncatedPullback g hX hY φ ≫
        ((DerivedCategory.TStructure.t (C := DifferentialStackModules Y)).truncGE (-1)).map dL.hom =
      dE.hom ≫ dmTruncatedPullback a hX hY φ := by
  haveI : IsIso (((DerivedCategory.TStructure.t (C := DifferentialStackModules Y)).truncGE (-1)).map
      ((dmStackDerivedPullback a hX hY).map
        ((DerivedCategory.TStructure.t.truncGEπ (-1)).app L))) :=
    dmDerivedPullbackTruncatedProjection a hX hY L (-1)
  refine (cancel_mono (((DerivedCategory.TStructure.t (C := DifferentialStackModules Y)).truncGE (-1)).map
      ((dmStackDerivedPullback a hX hY).map
        ((DerivedCategory.TStructure.t.truncGEπ (-1)).app L)))).mp ?_
  calc (dmTruncatedPullback g hX hY φ ≫
        ((DerivedCategory.TStructure.t (C := DifferentialStackModules Y)).truncGE (-1)).map dL.hom) ≫
        ((DerivedCategory.TStructure.t (C := DifferentialStackModules Y)).truncGE (-1)).map
          ((dmStackDerivedPullback a hX hY).map
            ((DerivedCategory.TStructure.t.truncGEπ (-1)).app L))
      = dmTruncatedPullback g hX hY φ ≫
          ((DerivedCategory.TStructure.t (C := DifferentialStackModules Y)).truncGE (-1)).map
            (dL.hom ≫ (dmStackDerivedPullback a hX hY).map
              ((DerivedCategory.TStructure.t.truncGEπ (-1)).app L)) := by
        rw [Category.assoc, ← Functor.map_comp]
    _ = dmTruncatedPullback g hX hY φ ≫
          ((DerivedCategory.TStructure.t (C := DifferentialStackModules Y)).truncGE (-1)).map
            ((dmStackDerivedPullback g hX hY).map
              ((DerivedCategory.TStructure.t.truncGEπ (-1)).app L) ≫ ψ) := by
        rw [← hψ]
    _ = dmTruncatedPullback g hX hY φ ≫
          ((DerivedCategory.TStructure.t (C := DifferentialStackModules Y)).truncGE (-1)).map
            ((dmStackDerivedPullback g hX hY).map
              ((DerivedCategory.TStructure.t.truncGEπ (-1)).app L)) ≫
          ((DerivedCategory.TStructure.t (C := DifferentialStackModules Y)).truncGE (-1)).map ψ := by
        rw [Functor.map_comp]
    _ = (dmStackDerivedPullback g hX hY).map φ ≫
          (DerivedCategory.TStructure.t.truncGEπ (-1)).app _ ≫
          ((DerivedCategory.TStructure.t (C := DifferentialStackModules Y)).truncGE (-1)).map ψ := by
        rw [← Category.assoc (dmTruncatedPullback g hX hY φ) _ _, dmTruncatedPullback_comp_map_truncGEπ,
          Category.assoc]
    _ = (dmStackDerivedPullback g hX hY).map φ ≫ ψ ≫
          (DerivedCategory.TStructure.t.truncGEπ (-1)).app _ :=
        congrArg ((dmStackDerivedPullback g hX hY).map φ ≫ ·)
          ((DerivedCategory.TStructure.t.truncGEπ (-1)).naturality ψ).symm
    _ = dE.hom ≫ (dmStackDerivedPullback a hX hY).map φ ≫
          (DerivedCategory.TStructure.t.truncGEπ (-1)).app _ :=
        by
          rw [← Category.assoc ((dmStackDerivedPullback g hX hY).map φ) ψ
              ((DerivedCategory.TStructure.t.truncGEπ (-1)).app _),
            ← Category.assoc dE.hom ((dmStackDerivedPullback a hX hY).map φ)
              ((DerivedCategory.TStructure.t.truncGEπ (-1)).app _), h]
    _ = dE.hom ≫ (dmTruncatedPullback a hX hY φ ≫
          ((DerivedCategory.TStructure.t (C := DifferentialStackModules Y)).truncGE (-1)).map
            ((dmStackDerivedPullback a hX hY).map
              ((DerivedCategory.TStructure.t.truncGEπ (-1)).app L))) :=
        congrArg (dE.hom ≫ ·) (dmTruncatedPullback_comp_map_truncGEπ a hX hY φ).symm
    _ = (dE.hom ≫ dmTruncatedPullback a hX hY φ) ≫
          ((DerivedCategory.TStructure.t (C := DifferentialStackModules Y)).truncGE (-1)).map
            ((dmStackDerivedPullback a hX hY).map
              ((DerivedCategory.TStructure.t.truncGEπ (-1)).app L)) :=
        (Category.assoc _ _ _).symm

end HodgeAtoms

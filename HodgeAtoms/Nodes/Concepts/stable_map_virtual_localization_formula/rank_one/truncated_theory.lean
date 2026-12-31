module

public import HodgeAtoms.Nodes.«def».chow.virtual_localization.truncated_equivariant_obstruction_theory_public.dmTruncation
import HodgeAtoms.Nodes.Concepts.dm_derived_pullback_truncated_projection
import HodgeAtoms.Nodes.«def».chow.virtual_localization.truncated_equivariant_obstruction_theory_public.dmTruncation.api
import TauCeti.Algebra.Homology.DerivedCategory.TStructure

/-!
# Truncating the target of an obstruction morphism

An equivariant obstruction morphism to the full cotangent complex, followed by the truncation in
degrees at least `-1`, is equivariant and has the same properties on cohomology.
-/

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped MonObj Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u

attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false

/-- Pulling back a morphism to a full complex followed by the truncation map is the pullback of the
morphism followed by the truncation map of the pullback. -/
theorem dmTruncatedPullback_comp_truncGEπ {X Y : StackInGroupoids.{u}}
    (g : StackInGroupoids.Hom Y X) (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y)
    {E L : DerivedCategory (DifferentialStackModules X)} (φ : E ⟶ L) :
    dmTruncatedPullback g hX hY (φ ≫ (DerivedCategory.TStructure.t.truncGEπ (-1)).app L) =
      (dmStackDerivedPullback g hX hY).map φ ≫
        (DerivedCategory.TStructure.t.truncGEπ (-1)).app ((dmStackDerivedPullback g hX hY).obj L) := by
  have := dmDerivedPullbackTruncatedProjection g hX hY L (-1)
  refine (cancel_mono (((DerivedCategory.TStructure.t (C := DifferentialStackModules Y)).truncGE
    (-1)).map ((dmStackDerivedPullback g hX hY).map
      ((DerivedCategory.TStructure.t.truncGEπ (-1)).app L)))).mp ?_
  refine (dmTruncatedPullback_comp_map_truncGEπ g hX hY _).trans ?_
  rw [Functor.map_comp, Category.assoc, Category.assoc]
  exact congrArg _ ((DerivedCategory.TStructure.t.truncGEπ (-1)).naturality _)

/-- If a morphism intertwines two isomorphisms between pullbacks, so does its truncation. -/
theorem dmTruncatedPullback_intertwines {X Y : StackInGroupoids.{u}}
    (g a : StackInGroupoids.Hom Y X) (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y)
    {E L : DerivedCategory (DifferentialStackModules X)} (φ : E ⟶ L)
    (dE : (dmStackDerivedPullback g hX hY).obj E ≅ (dmStackDerivedPullback a hX hY).obj E)
    (dL : (dmStackDerivedPullback g hX hY).obj L ≅ (dmStackDerivedPullback a hX hY).obj L)
    (h : (dmStackDerivedPullback g hX hY).map φ ≫ dL.hom =
      dE.hom ≫ (dmStackDerivedPullback a hX hY).map φ) :
    dmTruncatedPullback g hX hY (φ ≫ (DerivedCategory.TStructure.t.truncGEπ (-1)).app L) ≫
        (DerivedCategory.TStructure.t.truncGE (-1)).map dL.hom =
      dE.hom ≫
        dmTruncatedPullback a hX hY (φ ≫ (DerivedCategory.TStructure.t.truncGEπ (-1)).app L) := by
  rw [dmTruncatedPullback_comp_truncGEπ, dmTruncatedPullback_comp_truncGEπ, Category.assoc]
  refine (congrArg _ ((DerivedCategory.TStructure.t.truncGEπ (-1)).naturality dL.hom).symm).trans ?_
  refine (Category.assoc _ _ _).symm.trans ?_
  refine (congrArg (· ≫ (DerivedCategory.TStructure.t.truncGEπ (-1)).app _) h).trans ?_
  exact Category.assoc _ _ _

section

variable {A : Type*} [Category A] [Abelian A] [HasDerivedCategory A]
  {E L : DerivedCategory A} (φ : E ⟶ L)

/-- Truncating the target in degrees at least `-1` keeps an isomorphism on `H^0`. -/
theorem isIso_homology_zero_comp_truncGEπ
    (h : IsIso ((DerivedCategory.homologyFunctor A 0).map φ)) :
    IsIso ((DerivedCategory.homologyFunctor A 0).map
      (φ ≫ (DerivedCategory.TStructure.t.truncGEπ (-1)).app L)) := by
  have := DerivedCategory.isIso_homologyFunctor_map_truncGEπ_app L (q := 0) (n := -1) (by decide)
  rw [Functor.map_comp]
  infer_instance

/-- Truncating the target in degrees at least `-1` keeps an epimorphism on `H^{-1}`. -/
theorem epi_homology_neg_one_comp_truncGEπ
    (h : Epi ((DerivedCategory.homologyFunctor A (-1)).map φ)) :
    Epi ((DerivedCategory.homologyFunctor A (-1)).map
      (φ ≫ (DerivedCategory.TStructure.t.truncGEπ (-1)).app L)) := by
  have := DerivedCategory.isIso_homologyFunctor_map_truncGEπ_app L (q := -1) (n := -1) le_rfl
  rw [Functor.map_comp]
  exact epi_comp _ _

end

end HodgeAtoms

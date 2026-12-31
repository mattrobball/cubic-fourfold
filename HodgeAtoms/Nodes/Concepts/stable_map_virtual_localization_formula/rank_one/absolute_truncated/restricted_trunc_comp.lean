module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.truncated_equivariant_obstruction_theory_public.dmTruncation
import HodgeAtoms.Nodes.«def».chow.virtual_localization.truncated_equivariant_obstruction_theory_public.dmTruncation.api
import HodgeAtoms.Nodes.Concepts.dm_derived_pullback_truncated_projection

/-!
# Composition laws for the truncated pullback of an arrow
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans MonObj

namespace HodgeAtoms

universe u

attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false

/-- The truncated pullback of a composite arrow is the pullback of its first factor followed by
the truncated pullback of its second factor. -/
theorem dmTruncatedPullback_comp_arrow {X Y : StackInGroupoids.{u}}
    (g : StackInGroupoids.Hom Y X) (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y)
    {E M L : DerivedCategory (DifferentialStackModules X)}
    (a : E ⟶ M) (b : M ⟶ (DerivedCategory.TStructure.t.truncGE (-1)).obj L) :
    dmTruncatedPullback g hX hY (a ≫ b) =
      (dmStackDerivedPullback g hX hY).map a ≫ dmTruncatedPullback g hX hY b := by
  haveI : IsIso (((DerivedCategory.TStructure.t (C := DifferentialStackModules Y)).truncGE (-1)).map
      ((dmStackDerivedPullback g hX hY).map
        ((DerivedCategory.TStructure.t.truncGEπ (-1)).app L))) :=
    dmDerivedPullbackTruncatedProjection g hX hY L (-1)
  refine (cancel_mono (((DerivedCategory.TStructure.t (C := DifferentialStackModules Y)).truncGE (-1)).map
      ((dmStackDerivedPullback g hX hY).map
        ((DerivedCategory.TStructure.t.truncGEπ (-1)).app L)))).mp ?_
  calc dmTruncatedPullback g hX hY (a ≫ b) ≫
        ((DerivedCategory.TStructure.t (C := DifferentialStackModules Y)).truncGE (-1)).map
          ((dmStackDerivedPullback g hX hY).map
            ((DerivedCategory.TStructure.t.truncGEπ (-1)).app L))
      = (dmStackDerivedPullback g hX hY).map (a ≫ b) ≫
          (DerivedCategory.TStructure.t.truncGEπ (-1)).app _ :=
        dmTruncatedPullback_comp_map_truncGEπ g hX hY _
    _ = (dmStackDerivedPullback g hX hY).map a ≫ (dmStackDerivedPullback g hX hY).map b ≫
          (DerivedCategory.TStructure.t.truncGEπ (-1)).app _ := by
        rw [Functor.map_comp, Category.assoc]
    _ = (dmStackDerivedPullback g hX hY).map a ≫ (dmTruncatedPullback g hX hY b ≫
          ((DerivedCategory.TStructure.t (C := DifferentialStackModules Y)).truncGE (-1)).map
            ((dmStackDerivedPullback g hX hY).map
              ((DerivedCategory.TStructure.t.truncGEπ (-1)).app L))) :=
        congrArg ((dmStackDerivedPullback g hX hY).map a ≫ ·)
          (dmTruncatedPullback_comp_map_truncGEπ g hX hY b).symm
    _ = ((dmStackDerivedPullback g hX hY).map a ≫ dmTruncatedPullback g hX hY b) ≫
          ((DerivedCategory.TStructure.t (C := DifferentialStackModules Y)).truncGE (-1)).map
            ((dmStackDerivedPullback g hX hY).map
              ((DerivedCategory.TStructure.t.truncGEπ (-1)).app L)) :=
        (Category.assoc _ _ _).symm

/-- The truncated pullback of an arrow followed by a truncation map is the truncated pullback of
the arrow followed by the truncation of its pullback. -/
theorem dmTruncatedPullback_comp_trunc_map {X Y : StackInGroupoids.{u}}
    (g : StackInGroupoids.Hom Y X) (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y)
    {E L M : DerivedCategory (DifferentialStackModules X)}
    (φ : E ⟶ (DerivedCategory.TStructure.t.truncGE (-1)).obj L) (θ : L ⟶ M) :
    dmTruncatedPullback g hX hY (φ ≫ (DerivedCategory.TStructure.t.truncGE (-1)).map θ) =
      dmTruncatedPullback g hX hY φ ≫
        ((DerivedCategory.TStructure.t (C := DifferentialStackModules Y)).truncGE (-1)).map
          ((dmStackDerivedPullback g hX hY).map θ) := by
  haveI : IsIso (((DerivedCategory.TStructure.t (C := DifferentialStackModules Y)).truncGE (-1)).map
      ((dmStackDerivedPullback g hX hY).map
        ((DerivedCategory.TStructure.t.truncGEπ (-1)).app M))) :=
    dmDerivedPullbackTruncatedProjection g hX hY M (-1)
  have h5 : ((DerivedCategory.TStructure.t (C := DifferentialStackModules Y)).truncGE (-1)).map
        ((dmStackDerivedPullback g hX hY).map
          ((DerivedCategory.TStructure.t.truncGEπ (-1)).app L)) ≫
        ((DerivedCategory.TStructure.t (C := DifferentialStackModules Y)).truncGE (-1)).map
          ((dmStackDerivedPullback g hX hY).map
            ((DerivedCategory.TStructure.t.truncGE (-1)).map θ)) =
      ((DerivedCategory.TStructure.t (C := DifferentialStackModules Y)).truncGE (-1)).map
          ((dmStackDerivedPullback g hX hY).map θ) ≫
        ((DerivedCategory.TStructure.t (C := DifferentialStackModules Y)).truncGE (-1)).map
          ((dmStackDerivedPullback g hX hY).map
            ((DerivedCategory.TStructure.t.truncGEπ (-1)).app M)) := by
    calc ((DerivedCategory.TStructure.t (C := DifferentialStackModules Y)).truncGE (-1)).map
          ((dmStackDerivedPullback g hX hY).map
            ((DerivedCategory.TStructure.t.truncGEπ (-1)).app L)) ≫
          ((DerivedCategory.TStructure.t (C := DifferentialStackModules Y)).truncGE (-1)).map
            ((dmStackDerivedPullback g hX hY).map
              ((DerivedCategory.TStructure.t.truncGE (-1)).map θ))
        = ((DerivedCategory.TStructure.t (C := DifferentialStackModules Y)).truncGE (-1)).map
            ((dmStackDerivedPullback g hX hY).map
              ((DerivedCategory.TStructure.t.truncGEπ (-1)).app L ≫
                (DerivedCategory.TStructure.t.truncGE (-1)).map θ)) := by
          rw [Functor.map_comp, Functor.map_comp]
      _ = ((DerivedCategory.TStructure.t (C := DifferentialStackModules Y)).truncGE (-1)).map
            ((dmStackDerivedPullback g hX hY).map
              (θ ≫ (DerivedCategory.TStructure.t.truncGEπ (-1)).app M)) :=
          congrArg (fun z => ((DerivedCategory.TStructure.t (C := DifferentialStackModules Y)).truncGE (-1)).map
            ((dmStackDerivedPullback g hX hY).map z))
            ((DerivedCategory.TStructure.t.truncGEπ (-1)).naturality θ).symm
      _ = ((DerivedCategory.TStructure.t (C := DifferentialStackModules Y)).truncGE (-1)).map
            ((dmStackDerivedPullback g hX hY).map θ) ≫
          ((DerivedCategory.TStructure.t (C := DifferentialStackModules Y)).truncGE (-1)).map
            ((dmStackDerivedPullback g hX hY).map
              ((DerivedCategory.TStructure.t.truncGEπ (-1)).app M)) := by
          rw [Functor.map_comp, Functor.map_comp]
  refine (cancel_mono (((DerivedCategory.TStructure.t (C := DifferentialStackModules Y)).truncGE (-1)).map
      ((dmStackDerivedPullback g hX hY).map
        ((DerivedCategory.TStructure.t.truncGEπ (-1)).app M)))).mp ?_
  calc dmTruncatedPullback g hX hY (φ ≫ (DerivedCategory.TStructure.t.truncGE (-1)).map θ) ≫
        ((DerivedCategory.TStructure.t (C := DifferentialStackModules Y)).truncGE (-1)).map
          ((dmStackDerivedPullback g hX hY).map
            ((DerivedCategory.TStructure.t.truncGEπ (-1)).app M))
      = (dmStackDerivedPullback g hX hY).map (φ ≫ (DerivedCategory.TStructure.t.truncGE (-1)).map θ) ≫
          (DerivedCategory.TStructure.t.truncGEπ (-1)).app _ :=
        dmTruncatedPullback_comp_map_truncGEπ g hX hY _
    _ = (dmStackDerivedPullback g hX hY).map φ ≫
          (dmStackDerivedPullback g hX hY).map ((DerivedCategory.TStructure.t.truncGE (-1)).map θ) ≫
          (DerivedCategory.TStructure.t.truncGEπ (-1)).app _ := by
        rw [Functor.map_comp, Category.assoc]
    _ = (dmStackDerivedPullback g hX hY).map φ ≫ (DerivedCategory.TStructure.t.truncGEπ (-1)).app _ ≫
          ((DerivedCategory.TStructure.t (C := DifferentialStackModules Y)).truncGE (-1)).map
            ((dmStackDerivedPullback g hX hY).map
              ((DerivedCategory.TStructure.t.truncGE (-1)).map θ)) :=
        congrArg ((dmStackDerivedPullback g hX hY).map φ ≫ ·)
          ((DerivedCategory.TStructure.t.truncGEπ (-1)).naturality
            ((dmStackDerivedPullback g hX hY).map
              ((DerivedCategory.TStructure.t.truncGE (-1)).map θ)))
    _ = (dmTruncatedPullback g hX hY φ ≫
          ((DerivedCategory.TStructure.t (C := DifferentialStackModules Y)).truncGE (-1)).map
            ((dmStackDerivedPullback g hX hY).map
              ((DerivedCategory.TStructure.t.truncGEπ (-1)).app L))) ≫
          (((DerivedCategory.TStructure.t (C := DifferentialStackModules Y)).truncGE (-1)).map
            ((dmStackDerivedPullback g hX hY).map
              ((DerivedCategory.TStructure.t.truncGE (-1)).map θ))) := by
        rw [← Category.assoc, ← dmTruncatedPullback_comp_map_truncGEπ g hX hY φ]
    _ = dmTruncatedPullback g hX hY φ ≫
          (((DerivedCategory.TStructure.t (C := DifferentialStackModules Y)).truncGE (-1)).map
            ((dmStackDerivedPullback g hX hY).map θ) ≫
          ((DerivedCategory.TStructure.t (C := DifferentialStackModules Y)).truncGE (-1)).map
            ((dmStackDerivedPullback g hX hY).map
              ((DerivedCategory.TStructure.t.truncGEπ (-1)).app M))) := by
        rw [Category.assoc, h5]
    _ = (dmTruncatedPullback g hX hY φ ≫
          ((DerivedCategory.TStructure.t (C := DifferentialStackModules Y)).truncGE (-1)).map
            ((dmStackDerivedPullback g hX hY).map θ)) ≫
          ((DerivedCategory.TStructure.t (C := DifferentialStackModules Y)).truncGE (-1)).map
            ((dmStackDerivedPullback g hX hY).map
              ((DerivedCategory.TStructure.t.truncGEπ (-1)).app M)) :=
        (Category.assoc _ _ _).symm

/-- The truncated pullback along a composite map is the truncated pullback along the second factor
followed by the truncated pullback along the first, up to the composition comparison. -/
theorem dmTruncatedPullback_comp_comp {X P Y : StackInGroupoids.{u}}
    (p : StackInGroupoids.Hom P X) (κ : StackInGroupoids.Hom Y P)
    (hX : IsDeligneMumford X) (hP : IsDeligneMumford P) (hY : IsDeligneMumford Y)
    {K L : DerivedCategory (DifferentialStackModules X)}
    (φ : K ⟶ (DerivedCategory.TStructure.t.truncGE (-1)).obj L) :
    ((dmTruncatedPullback κ hP hY (dmTruncatedPullback p hX hP φ)) ≫ (((DerivedCategory.TStructure.t (C := DifferentialStackModules Y)).truncGE (-1)).map ((dmDerivedPullbackCompIso p κ hX hP hY).inv.app L))) =
      (((dmDerivedPullbackCompIso p κ hX hP hY).inv.app K) ≫ (dmTruncatedPullback (κ.vcomp p) hX hY φ)) := by
  haveI : IsIso (((DerivedCategory.TStructure.t (C := DifferentialStackModules Y)).truncGE (-1)).map ((dmStackDerivedPullback (κ.vcomp p) hX hY).map ((DerivedCategory.TStructure.t.truncGEπ (-1)).app L))) :=
    dmDerivedPullbackTruncatedProjection (κ.vcomp p) hX hY L (-1)
  haveI : IsIso (((DerivedCategory.TStructure.t (C := DifferentialStackModules Y)).truncGE (-1)).map ((dmStackDerivedPullback (κ.vcomp p) hX hY).map ((DerivedCategory.TStructure.t.truncGEπ (-1)).app ((DerivedCategory.TStructure.t.truncGE (-1)).obj L)))) :=
    dmDerivedPullbackTruncatedProjection (κ.vcomp p) hX hY ((DerivedCategory.TStructure.t.truncGE (-1)).obj L) (-1)
  haveI : IsIso (((DerivedCategory.TStructure.t (C := DifferentialStackModules Y)).truncGE (-1)).map ((dmStackDerivedPullback κ hP hY).map ((DerivedCategory.TStructure.t.truncGEπ (-1)).app ((dmStackDerivedPullback p hX hP).obj ((DerivedCategory.TStructure.t.truncGE (-1)).obj ((DerivedCategory.TStructure.t.truncGE (-1)).obj L)))))) :=
    dmDerivedPullbackTruncatedProjection κ hP hY _ (-1)
  have h1 : ((((DerivedCategory.TStructure.t (C := DifferentialStackModules Y)).truncGE (-1)).map ((dmDerivedPullbackCompIso p κ hX hP hY).inv.app L)) ≫ (((DerivedCategory.TStructure.t (C := DifferentialStackModules Y)).truncGE (-1)).map ((dmStackDerivedPullback (κ.vcomp p) hX hY).map ((DerivedCategory.TStructure.t.truncGEπ (-1)).app L)))) =
      ((((DerivedCategory.TStructure.t (C := DifferentialStackModules Y)).truncGE (-1)).map ((dmStackDerivedPullback κ hP hY).map ((dmStackDerivedPullback p hX hP).map ((DerivedCategory.TStructure.t.truncGEπ (-1)).app L)))) ≫ (((DerivedCategory.TStructure.t (C := DifferentialStackModules Y)).truncGE (-1)).map ((dmDerivedPullbackCompIso p κ hX hP hY).inv.app ((DerivedCategory.TStructure.t.truncGE (-1)).obj L)))) := by
    calc ((((DerivedCategory.TStructure.t (C := DifferentialStackModules Y)).truncGE (-1)).map ((dmDerivedPullbackCompIso p κ hX hP hY).inv.app L)) ≫ (((DerivedCategory.TStructure.t (C := DifferentialStackModules Y)).truncGE (-1)).map ((dmStackDerivedPullback (κ.vcomp p) hX hY).map ((DerivedCategory.TStructure.t.truncGEπ (-1)).app L))))
        = (((DerivedCategory.TStructure.t (C := DifferentialStackModules Y)).truncGE (-1)).map (((dmDerivedPullbackCompIso p κ hX hP hY).inv.app L) ≫ ((dmStackDerivedPullback (κ.vcomp p) hX hY).map ((DerivedCategory.TStructure.t.truncGEπ (-1)).app L)))) := by
          rw [← Functor.map_comp]
      _ = (((DerivedCategory.TStructure.t (C := DifferentialStackModules Y)).truncGE (-1)).map (((dmStackDerivedPullback κ hP hY).map ((dmStackDerivedPullback p hX hP).map ((DerivedCategory.TStructure.t.truncGEπ (-1)).app L))) ≫ ((dmDerivedPullbackCompIso p κ hX hP hY).inv.app ((DerivedCategory.TStructure.t.truncGE (-1)).obj L)))) :=
          congrArg (fun z => (((DerivedCategory.TStructure.t (C := DifferentialStackModules Y)).truncGE (-1)).map z))
            ((dmDerivedPullbackCompIso p κ hX hP hY).inv.naturality ((DerivedCategory.TStructure.t.truncGEπ (-1)).app L)).symm
      _ = ((((DerivedCategory.TStructure.t (C := DifferentialStackModules Y)).truncGE (-1)).map ((dmStackDerivedPullback κ hP hY).map ((dmStackDerivedPullback p hX hP).map ((DerivedCategory.TStructure.t.truncGEπ (-1)).app L)))) ≫ (((DerivedCategory.TStructure.t (C := DifferentialStackModules Y)).truncGE (-1)).map ((dmDerivedPullbackCompIso p κ hX hP hY).inv.app ((DerivedCategory.TStructure.t.truncGE (-1)).obj L)))) := by
          rw [Functor.map_comp]
  have h2 : ((((DerivedCategory.TStructure.t (C := DifferentialStackModules Y)).truncGE (-1)).map ((dmDerivedPullbackCompIso p κ hX hP hY).inv.app ((DerivedCategory.TStructure.t.truncGE (-1)).obj L))) ≫ (((DerivedCategory.TStructure.t (C := DifferentialStackModules Y)).truncGE (-1)).map ((dmStackDerivedPullback (κ.vcomp p) hX hY).map ((DerivedCategory.TStructure.t.truncGEπ (-1)).app ((DerivedCategory.TStructure.t.truncGE (-1)).obj L))))) =
      ((((DerivedCategory.TStructure.t (C := DifferentialStackModules Y)).truncGE (-1)).map ((dmStackDerivedPullback κ hP hY).map ((dmStackDerivedPullback p hX hP).map ((DerivedCategory.TStructure.t.truncGEπ (-1)).app ((DerivedCategory.TStructure.t.truncGE (-1)).obj L))))) ≫ (((DerivedCategory.TStructure.t (C := DifferentialStackModules Y)).truncGE (-1)).map ((dmDerivedPullbackCompIso p κ hX hP hY).inv.app ((DerivedCategory.TStructure.t.truncGE (-1)).obj ((DerivedCategory.TStructure.t.truncGE (-1)).obj L))))) := by
    calc ((((DerivedCategory.TStructure.t (C := DifferentialStackModules Y)).truncGE (-1)).map ((dmDerivedPullbackCompIso p κ hX hP hY).inv.app ((DerivedCategory.TStructure.t.truncGE (-1)).obj L))) ≫ (((DerivedCategory.TStructure.t (C := DifferentialStackModules Y)).truncGE (-1)).map ((dmStackDerivedPullback (κ.vcomp p) hX hY).map ((DerivedCategory.TStructure.t.truncGEπ (-1)).app ((DerivedCategory.TStructure.t.truncGE (-1)).obj L)))))
        = (((DerivedCategory.TStructure.t (C := DifferentialStackModules Y)).truncGE (-1)).map (((dmDerivedPullbackCompIso p κ hX hP hY).inv.app ((DerivedCategory.TStructure.t.truncGE (-1)).obj L)) ≫ ((dmStackDerivedPullback (κ.vcomp p) hX hY).map ((DerivedCategory.TStructure.t.truncGEπ (-1)).app ((DerivedCategory.TStructure.t.truncGE (-1)).obj L))))) := by
          rw [← Functor.map_comp]
      _ = (((DerivedCategory.TStructure.t (C := DifferentialStackModules Y)).truncGE (-1)).map (((dmStackDerivedPullback κ hP hY).map ((dmStackDerivedPullback p hX hP).map ((DerivedCategory.TStructure.t.truncGEπ (-1)).app ((DerivedCategory.TStructure.t.truncGE (-1)).obj L)))) ≫ ((dmDerivedPullbackCompIso p κ hX hP hY).inv.app ((DerivedCategory.TStructure.t.truncGE (-1)).obj ((DerivedCategory.TStructure.t.truncGE (-1)).obj L))))) :=
          congrArg (fun z => (((DerivedCategory.TStructure.t (C := DifferentialStackModules Y)).truncGE (-1)).map z))
            ((dmDerivedPullbackCompIso p κ hX hP hY).inv.naturality ((DerivedCategory.TStructure.t.truncGEπ (-1)).app ((DerivedCategory.TStructure.t.truncGE (-1)).obj L))).symm
      _ = ((((DerivedCategory.TStructure.t (C := DifferentialStackModules Y)).truncGE (-1)).map ((dmStackDerivedPullback κ hP hY).map ((dmStackDerivedPullback p hX hP).map ((DerivedCategory.TStructure.t.truncGEπ (-1)).app ((DerivedCategory.TStructure.t.truncGE (-1)).obj L))))) ≫ (((DerivedCategory.TStructure.t (C := DifferentialStackModules Y)).truncGE (-1)).map ((dmDerivedPullbackCompIso p κ hX hP hY).inv.app ((DerivedCategory.TStructure.t.truncGE (-1)).obj ((DerivedCategory.TStructure.t.truncGE (-1)).obj L))))) := by
          rw [Functor.map_comp]
  have hκ : ((((DerivedCategory.TStructure.t (C := DifferentialStackModules Y)).truncGE (-1)).map ((dmStackDerivedPullback κ hP hY).map (((dmStackDerivedPullback p hX hP).map ((DerivedCategory.TStructure.t.truncGEπ (-1)).app L)) ≫ ((dmStackDerivedPullback p hX hP).map ((DerivedCategory.TStructure.t.truncGEπ (-1)).app ((DerivedCategory.TStructure.t.truncGE (-1)).obj L)))))) ≫ (((DerivedCategory.TStructure.t (C := DifferentialStackModules Y)).truncGE (-1)).map ((dmStackDerivedPullback κ hP hY).map ((DerivedCategory.TStructure.t.truncGEπ (-1)).app ((dmStackDerivedPullback p hX hP).obj ((DerivedCategory.TStructure.t.truncGE (-1)).obj ((DerivedCategory.TStructure.t.truncGE (-1)).obj L))))))) =
      ((((DerivedCategory.TStructure.t (C := DifferentialStackModules Y)).truncGE (-1)).map ((dmStackDerivedPullback κ hP hY).map ((DerivedCategory.TStructure.t.truncGEπ (-1)).app ((dmStackDerivedPullback p hX hP).obj L)))) ≫ (((DerivedCategory.TStructure.t (C := DifferentialStackModules Y)).truncGE (-1)).map ((dmStackDerivedPullback κ hP hY).map (((DerivedCategory.TStructure.t (C := DifferentialStackModules P)).truncGE (-1)).map (((dmStackDerivedPullback p hX hP).map ((DerivedCategory.TStructure.t.truncGEπ (-1)).app L)) ≫ ((dmStackDerivedPullback p hX hP).map ((DerivedCategory.TStructure.t.truncGEπ (-1)).app ((DerivedCategory.TStructure.t.truncGE (-1)).obj L)))))))) := by
    calc ((((DerivedCategory.TStructure.t (C := DifferentialStackModules Y)).truncGE (-1)).map ((dmStackDerivedPullback κ hP hY).map (((dmStackDerivedPullback p hX hP).map ((DerivedCategory.TStructure.t.truncGEπ (-1)).app L)) ≫ ((dmStackDerivedPullback p hX hP).map ((DerivedCategory.TStructure.t.truncGEπ (-1)).app ((DerivedCategory.TStructure.t.truncGE (-1)).obj L)))))) ≫ (((DerivedCategory.TStructure.t (C := DifferentialStackModules Y)).truncGE (-1)).map ((dmStackDerivedPullback κ hP hY).map ((DerivedCategory.TStructure.t.truncGEπ (-1)).app ((dmStackDerivedPullback p hX hP).obj ((DerivedCategory.TStructure.t.truncGE (-1)).obj ((DerivedCategory.TStructure.t.truncGE (-1)).obj L)))))))
        = (((DerivedCategory.TStructure.t (C := DifferentialStackModules Y)).truncGE (-1)).map ((dmStackDerivedPullback κ hP hY).map ((((dmStackDerivedPullback p hX hP).map ((DerivedCategory.TStructure.t.truncGEπ (-1)).app L)) ≫ ((dmStackDerivedPullback p hX hP).map ((DerivedCategory.TStructure.t.truncGEπ (-1)).app ((DerivedCategory.TStructure.t.truncGE (-1)).obj L)))) ≫ ((DerivedCategory.TStructure.t.truncGEπ (-1)).app ((dmStackDerivedPullback p hX hP).obj ((DerivedCategory.TStructure.t.truncGE (-1)).obj ((DerivedCategory.TStructure.t.truncGE (-1)).obj L))))))) := by
          rw [← Functor.map_comp, ← Functor.map_comp]
      _ = (((DerivedCategory.TStructure.t (C := DifferentialStackModules Y)).truncGE (-1)).map ((dmStackDerivedPullback κ hP hY).map (((DerivedCategory.TStructure.t.truncGEπ (-1)).app ((dmStackDerivedPullback p hX hP).obj L)) ≫ (((DerivedCategory.TStructure.t (C := DifferentialStackModules P)).truncGE (-1)).map (((dmStackDerivedPullback p hX hP).map ((DerivedCategory.TStructure.t.truncGEπ (-1)).app L)) ≫ ((dmStackDerivedPullback p hX hP).map ((DerivedCategory.TStructure.t.truncGEπ (-1)).app ((DerivedCategory.TStructure.t.truncGE (-1)).obj L)))))))) :=
          congrArg (fun z => (((DerivedCategory.TStructure.t (C := DifferentialStackModules Y)).truncGE (-1)).map ((dmStackDerivedPullback κ hP hY).map z)))
            ((DerivedCategory.TStructure.t.truncGEπ (-1)).naturality (((dmStackDerivedPullback p hX hP).map ((DerivedCategory.TStructure.t.truncGEπ (-1)).app L)) ≫ ((dmStackDerivedPullback p hX hP).map ((DerivedCategory.TStructure.t.truncGEπ (-1)).app ((DerivedCategory.TStructure.t.truncGE (-1)).obj L)))))
      _ = ((((DerivedCategory.TStructure.t (C := DifferentialStackModules Y)).truncGE (-1)).map ((dmStackDerivedPullback κ hP hY).map ((DerivedCategory.TStructure.t.truncGEπ (-1)).app ((dmStackDerivedPullback p hX hP).obj L)))) ≫ (((DerivedCategory.TStructure.t (C := DifferentialStackModules Y)).truncGE (-1)).map ((dmStackDerivedPullback κ hP hY).map (((DerivedCategory.TStructure.t (C := DifferentialStackModules P)).truncGE (-1)).map (((dmStackDerivedPullback p hX hP).map ((DerivedCategory.TStructure.t.truncGEπ (-1)).app L)) ≫ ((dmStackDerivedPullback p hX hP).map ((DerivedCategory.TStructure.t.truncGEπ (-1)).app ((DerivedCategory.TStructure.t.truncGE (-1)).obj L)))))))) := by
          rw [Functor.map_comp, Functor.map_comp]
  have hcompκ : ((dmTruncatedPullback κ hP hY (dmTruncatedPullback p hX hP φ)) ≫ (((DerivedCategory.TStructure.t (C := DifferentialStackModules Y)).truncGE (-1)).map ((dmStackDerivedPullback κ hP hY).map ((DerivedCategory.TStructure.t.truncGEπ (-1)).app ((dmStackDerivedPullback p hX hP).obj L))))) =
      (((dmStackDerivedPullback κ hP hY).map (dmTruncatedPullback p hX hP φ)) ≫ ((DerivedCategory.TStructure.t.truncGEπ (-1)).app _)) :=
    dmTruncatedPullback_comp_map_truncGEπ κ hP hY _
  have hcompp : ((dmTruncatedPullback p hX hP φ) ≫ (((DerivedCategory.TStructure.t (C := DifferentialStackModules P)).truncGE (-1)).map (((dmStackDerivedPullback p hX hP).map ((DerivedCategory.TStructure.t.truncGEπ (-1)).app L)) ≫ ((dmStackDerivedPullback p hX hP).map ((DerivedCategory.TStructure.t.truncGEπ (-1)).app ((DerivedCategory.TStructure.t.truncGE (-1)).obj L)))))) =
      (((dmStackDerivedPullback p hX hP).map (φ ≫ ((DerivedCategory.TStructure.t.truncGEπ (-1)).app ((DerivedCategory.TStructure.t.truncGE (-1)).obj L)))) ≫ ((DerivedCategory.TStructure.t.truncGEπ (-1)).app _)) := by
    calc ((dmTruncatedPullback p hX hP φ) ≫ (((DerivedCategory.TStructure.t (C := DifferentialStackModules P)).truncGE (-1)).map (((dmStackDerivedPullback p hX hP).map ((DerivedCategory.TStructure.t.truncGEπ (-1)).app L)) ≫ ((dmStackDerivedPullback p hX hP).map ((DerivedCategory.TStructure.t.truncGEπ (-1)).app ((DerivedCategory.TStructure.t.truncGE (-1)).obj L))))))
        = ((dmTruncatedPullback p hX hP φ) ≫ ((((DerivedCategory.TStructure.t (C := DifferentialStackModules P)).truncGE (-1)).map ((dmStackDerivedPullback p hX hP).map ((DerivedCategory.TStructure.t.truncGEπ (-1)).app L))) ≫ (((DerivedCategory.TStructure.t (C := DifferentialStackModules P)).truncGE (-1)).map ((dmStackDerivedPullback p hX hP).map ((DerivedCategory.TStructure.t.truncGEπ (-1)).app ((DerivedCategory.TStructure.t.truncGE (-1)).obj L)))))) := by
          rw [Functor.map_comp]
      _ = (((dmStackDerivedPullback p hX hP).map φ) ≫ (((DerivedCategory.TStructure.t.truncGEπ (-1)).app _) ≫ (((DerivedCategory.TStructure.t (C := DifferentialStackModules P)).truncGE (-1)).map ((dmStackDerivedPullback p hX hP).map ((DerivedCategory.TStructure.t.truncGEπ (-1)).app ((DerivedCategory.TStructure.t.truncGE (-1)).obj L)))))) := by
          rw [← Category.assoc, dmTruncatedPullback_comp_map_truncGEπ, Category.assoc]
      _ = (((dmStackDerivedPullback p hX hP).map φ) ≫ (((dmStackDerivedPullback p hX hP).map ((DerivedCategory.TStructure.t.truncGEπ (-1)).app ((DerivedCategory.TStructure.t.truncGE (-1)).obj L))) ≫ ((DerivedCategory.TStructure.t.truncGEπ (-1)).app _))) :=
          congrArg (((dmStackDerivedPullback p hX hP).map φ) ≫ ·)
            ((DerivedCategory.TStructure.t.truncGEπ (-1)).naturality ((dmStackDerivedPullback p hX hP).map ((DerivedCategory.TStructure.t.truncGEπ (-1)).app ((DerivedCategory.TStructure.t.truncGE (-1)).obj L)))).symm
      _ = (((dmStackDerivedPullback p hX hP).map (φ ≫ ((DerivedCategory.TStructure.t.truncGEπ (-1)).app ((DerivedCategory.TStructure.t.truncGE (-1)).obj L)))) ≫ ((DerivedCategory.TStructure.t.truncGEπ (-1)).app _)) := by
          rw [← Category.assoc, ← Functor.map_comp]
  have hnatκ'' : (((dmStackDerivedPullback κ hP hY).map ((DerivedCategory.TStructure.t.truncGEπ (-1)).app ((dmStackDerivedPullback p hX hP).obj ((DerivedCategory.TStructure.t.truncGE (-1)).obj ((DerivedCategory.TStructure.t.truncGE (-1)).obj L))))) ≫ ((DerivedCategory.TStructure.t.truncGEπ (-1)).app _)) =
      (((DerivedCategory.TStructure.t.truncGEπ (-1)).app _) ≫ (((DerivedCategory.TStructure.t (C := DifferentialStackModules Y)).truncGE (-1)).map ((dmStackDerivedPullback κ hP hY).map ((DerivedCategory.TStructure.t.truncGEπ (-1)).app ((dmStackDerivedPullback p hX hP).obj ((DerivedCategory.TStructure.t.truncGE (-1)).obj ((DerivedCategory.TStructure.t.truncGE (-1)).obj L))))))) :=
    (DerivedCategory.TStructure.t.truncGEπ (-1)).naturality ((dmStackDerivedPullback κ hP hY).map ((DerivedCategory.TStructure.t.truncGEπ (-1)).app ((dmStackDerivedPullback p hX hP).obj ((DerivedCategory.TStructure.t.truncGE (-1)).obj ((DerivedCategory.TStructure.t.truncGE (-1)).obj L)))))
  have hinvκ'' : ((((dmStackDerivedPullback κ hP hY).map ((DerivedCategory.TStructure.t.truncGEπ (-1)).app ((dmStackDerivedPullback p hX hP).obj ((DerivedCategory.TStructure.t.truncGE (-1)).obj ((DerivedCategory.TStructure.t.truncGE (-1)).obj L))))) ≫ ((DerivedCategory.TStructure.t.truncGEπ (-1)).app _)) ≫ (inv (((DerivedCategory.TStructure.t (C := DifferentialStackModules Y)).truncGE (-1)).map ((dmStackDerivedPullback κ hP hY).map ((DerivedCategory.TStructure.t.truncGEπ (-1)).app ((dmStackDerivedPullback p hX hP).obj ((DerivedCategory.TStructure.t.truncGE (-1)).obj ((DerivedCategory.TStructure.t.truncGE (-1)).obj L)))))))) =
      ((DerivedCategory.TStructure.t.truncGEπ (-1)).app ((dmStackDerivedPullback κ hP hY).obj ((dmStackDerivedPullback p hX hP).obj ((DerivedCategory.TStructure.t.truncGE (-1)).obj ((DerivedCategory.TStructure.t.truncGE (-1)).obj L))))) := by
    simp only [hnatκ'', Category.assoc, IsIso.hom_inv_id, Category.comp_id, Functor.id_obj]
  have hnatcomp : (((DerivedCategory.TStructure.t.truncGEπ (-1)).app _) ≫ (((DerivedCategory.TStructure.t (C := DifferentialStackModules Y)).truncGE (-1)).map ((dmDerivedPullbackCompIso p κ hX hP hY).inv.app ((DerivedCategory.TStructure.t.truncGE (-1)).obj ((DerivedCategory.TStructure.t.truncGE (-1)).obj L))))) =
      (((dmDerivedPullbackCompIso p κ hX hP hY).inv.app ((DerivedCategory.TStructure.t.truncGE (-1)).obj ((DerivedCategory.TStructure.t.truncGE (-1)).obj L))) ≫ ((DerivedCategory.TStructure.t.truncGEπ (-1)).app _)) :=
    ((DerivedCategory.TStructure.t.truncGEπ (-1)).naturality ((dmDerivedPullbackCompIso p κ hX hP hY).inv.app ((DerivedCategory.TStructure.t.truncGE (-1)).obj ((DerivedCategory.TStructure.t.truncGE (-1)).obj L)))).symm
  have hnatφ : (((dmDerivedPullbackCompIso p κ hX hP hY).inv.app K) ≫ ((dmStackDerivedPullback (κ.vcomp p) hX hY).map (φ ≫ ((DerivedCategory.TStructure.t.truncGEπ (-1)).app ((DerivedCategory.TStructure.t.truncGE (-1)).obj L))))) =
      (((dmStackDerivedPullback κ hP hY).map ((dmStackDerivedPullback p hX hP).map (φ ≫ ((DerivedCategory.TStructure.t.truncGEπ (-1)).app ((DerivedCategory.TStructure.t.truncGE (-1)).obj L))))) ≫ ((dmDerivedPullbackCompIso p κ hX hP hY).inv.app ((DerivedCategory.TStructure.t.truncGE (-1)).obj ((DerivedCategory.TStructure.t.truncGE (-1)).obj L)))) :=
    ((dmDerivedPullbackCompIso p κ hX hP hY).inv.naturality (φ ≫ ((DerivedCategory.TStructure.t.truncGEπ (-1)).app ((DerivedCategory.TStructure.t.truncGE (-1)).obj L)))).symm
  have hcompκp : ((dmTruncatedPullback (κ.vcomp p) hX hY φ) ≫ (((DerivedCategory.TStructure.t (C := DifferentialStackModules Y)).truncGE (-1)).map ((dmStackDerivedPullback (κ.vcomp p) hX hY).map ((DerivedCategory.TStructure.t.truncGEπ (-1)).app L)))) =
      (((dmStackDerivedPullback (κ.vcomp p) hX hY).map φ) ≫ ((DerivedCategory.TStructure.t.truncGEπ (-1)).app _)) :=
    dmTruncatedPullback_comp_map_truncGEπ (κ.vcomp p) hX hY _
  have hnatκp2 : (((DerivedCategory.TStructure.t.truncGEπ (-1)).app ((dmStackDerivedPullback (κ.vcomp p) hX hY).obj ((DerivedCategory.TStructure.t.truncGE (-1)).obj L))) ≫ (((DerivedCategory.TStructure.t (C := DifferentialStackModules Y)).truncGE (-1)).map ((dmStackDerivedPullback (κ.vcomp p) hX hY).map ((DerivedCategory.TStructure.t.truncGEπ (-1)).app ((DerivedCategory.TStructure.t.truncGE (-1)).obj L))))) =
      (((dmStackDerivedPullback (κ.vcomp p) hX hY).map ((DerivedCategory.TStructure.t.truncGEπ (-1)).app ((DerivedCategory.TStructure.t.truncGE (-1)).obj L))) ≫ ((DerivedCategory.TStructure.t.truncGEπ (-1)).app _)) :=
    ((DerivedCategory.TStructure.t.truncGEπ (-1)).naturality ((dmStackDerivedPullback (κ.vcomp p) hX hY).map ((DerivedCategory.TStructure.t.truncGEπ (-1)).app ((DerivedCategory.TStructure.t.truncGE (-1)).obj L)))).symm
  have hnatW : (((DerivedCategory.TStructure.t.truncGEπ (-1)).app _) ≫ (((DerivedCategory.TStructure.t (C := DifferentialStackModules Y)).truncGE (-1)).map ((dmStackDerivedPullback κ hP hY).map (((DerivedCategory.TStructure.t (C := DifferentialStackModules P)).truncGE (-1)).map (((dmStackDerivedPullback p hX hP).map ((DerivedCategory.TStructure.t.truncGEπ (-1)).app L)) ≫ ((dmStackDerivedPullback p hX hP).map ((DerivedCategory.TStructure.t.truncGEπ (-1)).app ((DerivedCategory.TStructure.t.truncGE (-1)).obj L)))))))) =
      (((dmStackDerivedPullback κ hP hY).map (((DerivedCategory.TStructure.t (C := DifferentialStackModules P)).truncGE (-1)).map (((dmStackDerivedPullback p hX hP).map ((DerivedCategory.TStructure.t.truncGEπ (-1)).app L)) ≫ ((dmStackDerivedPullback p hX hP).map ((DerivedCategory.TStructure.t.truncGEπ (-1)).app ((DerivedCategory.TStructure.t.truncGE (-1)).obj L)))))) ≫ ((DerivedCategory.TStructure.t.truncGEπ (-1)).app _)) :=
    ((DerivedCategory.TStructure.t.truncGEπ (-1)).naturality ((dmStackDerivedPullback κ hP hY).map (((DerivedCategory.TStructure.t (C := DifferentialStackModules P)).truncGE (-1)).map (((dmStackDerivedPullback p hX hP).map ((DerivedCategory.TStructure.t.truncGEπ (-1)).app L)) ≫ ((dmStackDerivedPullback p hX hP).map ((DerivedCategory.TStructure.t.truncGEπ (-1)).app ((DerivedCategory.TStructure.t.truncGE (-1)).obj L))))))).symm
  refine (cancel_mono ((((DerivedCategory.TStructure.t (C := DifferentialStackModules Y)).truncGE (-1)).map ((dmStackDerivedPullback (κ.vcomp p) hX hY).map ((DerivedCategory.TStructure.t.truncGEπ (-1)).app L))) ≫ (((DerivedCategory.TStructure.t (C := DifferentialStackModules Y)).truncGE (-1)).map ((dmStackDerivedPullback (κ.vcomp p) hX hY).map ((DerivedCategory.TStructure.t.truncGEπ (-1)).app ((DerivedCategory.TStructure.t.truncGE (-1)).obj L)))))).mp ?_
  calc (((dmTruncatedPullback κ hP hY (dmTruncatedPullback p hX hP φ)) ≫ (((DerivedCategory.TStructure.t (C := DifferentialStackModules Y)).truncGE (-1)).map ((dmDerivedPullbackCompIso p κ hX hP hY).inv.app L))) ≫ ((((DerivedCategory.TStructure.t (C := DifferentialStackModules Y)).truncGE (-1)).map ((dmStackDerivedPullback (κ.vcomp p) hX hY).map ((DerivedCategory.TStructure.t.truncGEπ (-1)).app L))) ≫ (((DerivedCategory.TStructure.t (C := DifferentialStackModules Y)).truncGE (-1)).map ((dmStackDerivedPullback (κ.vcomp p) hX hY).map ((DerivedCategory.TStructure.t.truncGEπ (-1)).app ((DerivedCategory.TStructure.t.truncGE (-1)).obj L))))))
      = ((dmTruncatedPullback κ hP hY (dmTruncatedPullback p hX hP φ)) ≫ ((((DerivedCategory.TStructure.t (C := DifferentialStackModules Y)).truncGE (-1)).map ((dmStackDerivedPullback κ hP hY).map (((dmStackDerivedPullback p hX hP).map ((DerivedCategory.TStructure.t.truncGEπ (-1)).app L)) ≫ ((dmStackDerivedPullback p hX hP).map ((DerivedCategory.TStructure.t.truncGEπ (-1)).app ((DerivedCategory.TStructure.t.truncGE (-1)).obj L)))))) ≫ (((DerivedCategory.TStructure.t (C := DifferentialStackModules Y)).truncGE (-1)).map ((dmDerivedPullbackCompIso p κ hX hP hY).inv.app ((DerivedCategory.TStructure.t.truncGE (-1)).obj ((DerivedCategory.TStructure.t.truncGE (-1)).obj L)))))) := by
        simp only [Category.assoc, ← Functor.map_comp]
        exact congrArg (fun z => (dmTruncatedPullback κ hP hY (dmTruncatedPullback p hX hP φ)) ≫ (((DerivedCategory.TStructure.t (C := DifferentialStackModules Y)).truncGE (-1)).map z)) (((dmDerivedPullbackCompIso p κ hX hP hY).inv.naturality (((DerivedCategory.TStructure.t.truncGEπ (-1)).app L) ≫ ((DerivedCategory.TStructure.t.truncGEπ (-1)).app ((DerivedCategory.TStructure.t.truncGE (-1)).obj L)))).symm)
    _ = ((dmTruncatedPullback κ hP hY (dmTruncatedPullback p hX hP φ)) ≫ (((((DerivedCategory.TStructure.t (C := DifferentialStackModules Y)).truncGE (-1)).map ((dmStackDerivedPullback κ hP hY).map (((dmStackDerivedPullback p hX hP).map ((DerivedCategory.TStructure.t.truncGEπ (-1)).app L)) ≫ ((dmStackDerivedPullback p hX hP).map ((DerivedCategory.TStructure.t.truncGEπ (-1)).app ((DerivedCategory.TStructure.t.truncGE (-1)).obj L)))))) ≫ (((DerivedCategory.TStructure.t (C := DifferentialStackModules Y)).truncGE (-1)).map ((dmStackDerivedPullback κ hP hY).map ((DerivedCategory.TStructure.t.truncGEπ (-1)).app ((dmStackDerivedPullback p hX hP).obj ((DerivedCategory.TStructure.t.truncGE (-1)).obj ((DerivedCategory.TStructure.t.truncGE (-1)).obj L))))))) ≫ ((inv (((DerivedCategory.TStructure.t (C := DifferentialStackModules Y)).truncGE (-1)).map ((dmStackDerivedPullback κ hP hY).map ((DerivedCategory.TStructure.t.truncGEπ (-1)).app ((dmStackDerivedPullback p hX hP).obj ((DerivedCategory.TStructure.t.truncGE (-1)).obj ((DerivedCategory.TStructure.t.truncGE (-1)).obj L))))))) ≫ (((DerivedCategory.TStructure.t (C := DifferentialStackModules Y)).truncGE (-1)).map ((dmDerivedPullbackCompIso p κ hX hP hY).inv.app ((DerivedCategory.TStructure.t.truncGE (-1)).obj ((DerivedCategory.TStructure.t.truncGE (-1)).obj L))))))) := by
        simp only [Category.assoc, IsIso.hom_inv_id_assoc]
    _ = ((dmTruncatedPullback κ hP hY (dmTruncatedPullback p hX hP φ)) ≫ (((((DerivedCategory.TStructure.t (C := DifferentialStackModules Y)).truncGE (-1)).map ((dmStackDerivedPullback κ hP hY).map ((DerivedCategory.TStructure.t.truncGEπ (-1)).app ((dmStackDerivedPullback p hX hP).obj L)))) ≫ (((DerivedCategory.TStructure.t (C := DifferentialStackModules Y)).truncGE (-1)).map ((dmStackDerivedPullback κ hP hY).map (((DerivedCategory.TStructure.t (C := DifferentialStackModules P)).truncGE (-1)).map (((dmStackDerivedPullback p hX hP).map ((DerivedCategory.TStructure.t.truncGEπ (-1)).app L)) ≫ ((dmStackDerivedPullback p hX hP).map ((DerivedCategory.TStructure.t.truncGEπ (-1)).app ((DerivedCategory.TStructure.t.truncGE (-1)).obj L)))))))) ≫ ((inv (((DerivedCategory.TStructure.t (C := DifferentialStackModules Y)).truncGE (-1)).map ((dmStackDerivedPullback κ hP hY).map ((DerivedCategory.TStructure.t.truncGEπ (-1)).app ((dmStackDerivedPullback p hX hP).obj ((DerivedCategory.TStructure.t.truncGE (-1)).obj ((DerivedCategory.TStructure.t.truncGE (-1)).obj L))))))) ≫ (((DerivedCategory.TStructure.t (C := DifferentialStackModules Y)).truncGE (-1)).map ((dmDerivedPullbackCompIso p κ hX hP hY).inv.app ((DerivedCategory.TStructure.t.truncGE (-1)).obj ((DerivedCategory.TStructure.t.truncGE (-1)).obj L))))))) := by
        simp only [Category.assoc, reassoc_of% hκ]
    _ = (((dmStackDerivedPullback κ hP hY).map (dmTruncatedPullback p hX hP φ)) ≫ (((DerivedCategory.TStructure.t.truncGEπ (-1)).app _) ≫ ((((DerivedCategory.TStructure.t (C := DifferentialStackModules Y)).truncGE (-1)).map ((dmStackDerivedPullback κ hP hY).map (((DerivedCategory.TStructure.t (C := DifferentialStackModules P)).truncGE (-1)).map (((dmStackDerivedPullback p hX hP).map ((DerivedCategory.TStructure.t.truncGEπ (-1)).app L)) ≫ ((dmStackDerivedPullback p hX hP).map ((DerivedCategory.TStructure.t.truncGEπ (-1)).app ((DerivedCategory.TStructure.t.truncGE (-1)).obj L))))))) ≫ ((inv (((DerivedCategory.TStructure.t (C := DifferentialStackModules Y)).truncGE (-1)).map ((dmStackDerivedPullback κ hP hY).map ((DerivedCategory.TStructure.t.truncGEπ (-1)).app ((dmStackDerivedPullback p hX hP).obj ((DerivedCategory.TStructure.t.truncGE (-1)).obj ((DerivedCategory.TStructure.t.truncGE (-1)).obj L))))))) ≫ (((DerivedCategory.TStructure.t (C := DifferentialStackModules Y)).truncGE (-1)).map ((dmDerivedPullbackCompIso p κ hX hP hY).inv.app ((DerivedCategory.TStructure.t.truncGE (-1)).obj ((DerivedCategory.TStructure.t.truncGE (-1)).obj L)))))))) := by
        rw [← Category.assoc (dmTruncatedPullback κ hP hY (dmTruncatedPullback p hX hP φ)) ((((DerivedCategory.TStructure.t (C := DifferentialStackModules Y)).truncGE (-1)).map ((dmStackDerivedPullback κ hP hY).map ((DerivedCategory.TStructure.t.truncGEπ (-1)).app ((dmStackDerivedPullback p hX hP).obj L)))) ≫ (((DerivedCategory.TStructure.t (C := DifferentialStackModules Y)).truncGE (-1)).map ((dmStackDerivedPullback κ hP hY).map (((DerivedCategory.TStructure.t (C := DifferentialStackModules P)).truncGE (-1)).map (((dmStackDerivedPullback p hX hP).map ((DerivedCategory.TStructure.t.truncGEπ (-1)).app L)) ≫ ((dmStackDerivedPullback p hX hP).map ((DerivedCategory.TStructure.t.truncGEπ (-1)).app ((DerivedCategory.TStructure.t.truncGE (-1)).obj L)))))))) ((inv (((DerivedCategory.TStructure.t (C := DifferentialStackModules Y)).truncGE (-1)).map ((dmStackDerivedPullback κ hP hY).map ((DerivedCategory.TStructure.t.truncGEπ (-1)).app ((dmStackDerivedPullback p hX hP).obj ((DerivedCategory.TStructure.t.truncGE (-1)).obj ((DerivedCategory.TStructure.t.truncGE (-1)).obj L))))))) ≫ (((DerivedCategory.TStructure.t (C := DifferentialStackModules Y)).truncGE (-1)).map ((dmDerivedPullbackCompIso p κ hX hP hY).inv.app ((DerivedCategory.TStructure.t.truncGE (-1)).obj ((DerivedCategory.TStructure.t.truncGE (-1)).obj L))))), ← Category.assoc (dmTruncatedPullback κ hP hY (dmTruncatedPullback p hX hP φ)) (((DerivedCategory.TStructure.t (C := DifferentialStackModules Y)).truncGE (-1)).map ((dmStackDerivedPullback κ hP hY).map ((DerivedCategory.TStructure.t.truncGEπ (-1)).app ((dmStackDerivedPullback p hX hP).obj L)))) (((DerivedCategory.TStructure.t (C := DifferentialStackModules Y)).truncGE (-1)).map ((dmStackDerivedPullback κ hP hY).map (((DerivedCategory.TStructure.t (C := DifferentialStackModules P)).truncGE (-1)).map (((dmStackDerivedPullback p hX hP).map ((DerivedCategory.TStructure.t.truncGEπ (-1)).app L)) ≫ ((dmStackDerivedPullback p hX hP).map ((DerivedCategory.TStructure.t.truncGEπ (-1)).app ((DerivedCategory.TStructure.t.truncGE (-1)).obj L))))))), hcompκ]
        simp only [Category.assoc]
    _ = (((dmStackDerivedPullback κ hP hY).map (dmTruncatedPullback p hX hP φ)) ≫ (((dmStackDerivedPullback κ hP hY).map (((DerivedCategory.TStructure.t (C := DifferentialStackModules P)).truncGE (-1)).map (((dmStackDerivedPullback p hX hP).map ((DerivedCategory.TStructure.t.truncGEπ (-1)).app L)) ≫ ((dmStackDerivedPullback p hX hP).map ((DerivedCategory.TStructure.t.truncGEπ (-1)).app ((DerivedCategory.TStructure.t.truncGE (-1)).obj L)))))) ≫ (((DerivedCategory.TStructure.t.truncGEπ (-1)).app _) ≫ ((inv (((DerivedCategory.TStructure.t (C := DifferentialStackModules Y)).truncGE (-1)).map ((dmStackDerivedPullback κ hP hY).map ((DerivedCategory.TStructure.t.truncGEπ (-1)).app ((dmStackDerivedPullback p hX hP).obj ((DerivedCategory.TStructure.t.truncGE (-1)).obj ((DerivedCategory.TStructure.t.truncGE (-1)).obj L))))))) ≫ (((DerivedCategory.TStructure.t (C := DifferentialStackModules Y)).truncGE (-1)).map ((dmDerivedPullbackCompIso p κ hX hP hY).inv.app ((DerivedCategory.TStructure.t.truncGE (-1)).obj ((DerivedCategory.TStructure.t.truncGE (-1)).obj L)))))))) := by
        simp only [Category.assoc, Functor.id_obj, reassoc_of% hnatW]
    _ = ((((dmStackDerivedPullback κ hP hY).map ((dmStackDerivedPullback p hX hP).map (φ ≫ ((DerivedCategory.TStructure.t.truncGEπ (-1)).app ((DerivedCategory.TStructure.t.truncGE (-1)).obj L))))) ≫ ((dmStackDerivedPullback κ hP hY).map ((DerivedCategory.TStructure.t.truncGEπ (-1)).app ((dmStackDerivedPullback p hX hP).obj ((DerivedCategory.TStructure.t.truncGE (-1)).obj ((DerivedCategory.TStructure.t.truncGE (-1)).obj L)))))) ≫ (((DerivedCategory.TStructure.t.truncGEπ (-1)).app _) ≫ ((inv (((DerivedCategory.TStructure.t (C := DifferentialStackModules Y)).truncGE (-1)).map ((dmStackDerivedPullback κ hP hY).map ((DerivedCategory.TStructure.t.truncGEπ (-1)).app ((dmStackDerivedPullback p hX hP).obj ((DerivedCategory.TStructure.t.truncGE (-1)).obj ((DerivedCategory.TStructure.t.truncGE (-1)).obj L))))))) ≫ (((DerivedCategory.TStructure.t (C := DifferentialStackModules Y)).truncGE (-1)).map ((dmDerivedPullbackCompIso p κ hX hP hY).inv.app ((DerivedCategory.TStructure.t.truncGE (-1)).obj ((DerivedCategory.TStructure.t.truncGE (-1)).obj L))))))) := by
        rw [← Category.assoc ((dmStackDerivedPullback κ hP hY).map (dmTruncatedPullback p hX hP φ)) ((dmStackDerivedPullback κ hP hY).map (((DerivedCategory.TStructure.t (C := DifferentialStackModules P)).truncGE (-1)).map (((dmStackDerivedPullback p hX hP).map ((DerivedCategory.TStructure.t.truncGEπ (-1)).app L)) ≫ ((dmStackDerivedPullback p hX hP).map ((DerivedCategory.TStructure.t.truncGEπ (-1)).app ((DerivedCategory.TStructure.t.truncGE (-1)).obj L)))))) (((DerivedCategory.TStructure.t.truncGEπ (-1)).app _) ≫ ((inv (((DerivedCategory.TStructure.t (C := DifferentialStackModules Y)).truncGE (-1)).map ((dmStackDerivedPullback κ hP hY).map ((DerivedCategory.TStructure.t.truncGEπ (-1)).app ((dmStackDerivedPullback p hX hP).obj ((DerivedCategory.TStructure.t.truncGE (-1)).obj ((DerivedCategory.TStructure.t.truncGE (-1)).obj L))))))) ≫ (((DerivedCategory.TStructure.t (C := DifferentialStackModules Y)).truncGE (-1)).map ((dmDerivedPullbackCompIso p κ hX hP hY).inv.app ((DerivedCategory.TStructure.t.truncGE (-1)).obj ((DerivedCategory.TStructure.t.truncGE (-1)).obj L)))))), ← Functor.map_comp,
          hcompp, Functor.map_comp, Functor.map_comp]
    _ = (((dmStackDerivedPullback κ hP hY).map ((dmStackDerivedPullback p hX hP).map (φ ≫ ((DerivedCategory.TStructure.t.truncGEπ (-1)).app ((DerivedCategory.TStructure.t.truncGE (-1)).obj L))))) ≫ (((DerivedCategory.TStructure.t.truncGEπ (-1)).app _) ≫ (((DerivedCategory.TStructure.t (C := DifferentialStackModules Y)).truncGE (-1)).map ((dmDerivedPullbackCompIso p κ hX hP hY).inv.app ((DerivedCategory.TStructure.t.truncGE (-1)).obj ((DerivedCategory.TStructure.t.truncGE (-1)).obj L)))))) := by
        simp only [Category.assoc, Functor.comp_obj, reassoc_of% hinvκ'']
    _ = (((dmStackDerivedPullback κ hP hY).map ((dmStackDerivedPullback p hX hP).map (φ ≫ ((DerivedCategory.TStructure.t.truncGEπ (-1)).app ((DerivedCategory.TStructure.t.truncGE (-1)).obj L))))) ≫ (((dmDerivedPullbackCompIso p κ hX hP hY).inv.app ((DerivedCategory.TStructure.t.truncGE (-1)).obj ((DerivedCategory.TStructure.t.truncGE (-1)).obj L))) ≫ ((DerivedCategory.TStructure.t.truncGEπ (-1)).app _))) := by
        exact congrArg (((dmStackDerivedPullback κ hP hY).map ((dmStackDerivedPullback p hX hP).map (φ ≫ ((DerivedCategory.TStructure.t.truncGEπ (-1)).app ((DerivedCategory.TStructure.t.truncGE (-1)).obj L))))) ≫ ·) hnatcomp
    _ = (((dmDerivedPullbackCompIso p κ hX hP hY).inv.app K) ≫ (((dmStackDerivedPullback (κ.vcomp p) hX hY).map (φ ≫ ((DerivedCategory.TStructure.t.truncGEπ (-1)).app ((DerivedCategory.TStructure.t.truncGE (-1)).obj L)))) ≫ ((DerivedCategory.TStructure.t.truncGEπ (-1)).app _))) := by
        rw [← Category.assoc ((dmStackDerivedPullback κ hP hY).map ((dmStackDerivedPullback p hX hP).map (φ ≫ ((DerivedCategory.TStructure.t.truncGEπ (-1)).app ((DerivedCategory.TStructure.t.truncGE (-1)).obj L))))) ((dmDerivedPullbackCompIso p κ hX hP hY).inv.app ((DerivedCategory.TStructure.t.truncGE (-1)).obj ((DerivedCategory.TStructure.t.truncGE (-1)).obj L))) ((DerivedCategory.TStructure.t.truncGEπ (-1)).app _), ← hnatφ, Category.assoc]
    _ = ((((dmDerivedPullbackCompIso p κ hX hP hY).inv.app K) ≫ (dmTruncatedPullback (κ.vcomp p) hX hY φ)) ≫ ((((DerivedCategory.TStructure.t (C := DifferentialStackModules Y)).truncGE (-1)).map ((dmStackDerivedPullback (κ.vcomp p) hX hY).map ((DerivedCategory.TStructure.t.truncGEπ (-1)).app L))) ≫ (((DerivedCategory.TStructure.t (C := DifferentialStackModules Y)).truncGE (-1)).map ((dmStackDerivedPullback (κ.vcomp p) hX hY).map ((DerivedCategory.TStructure.t.truncGEπ (-1)).app ((DerivedCategory.TStructure.t.truncGE (-1)).obj L)))))) := by
        rw [Category.assoc ((dmDerivedPullbackCompIso p κ hX hP hY).inv.app K) (dmTruncatedPullback (κ.vcomp p) hX hY φ) ((((DerivedCategory.TStructure.t (C := DifferentialStackModules Y)).truncGE (-1)).map ((dmStackDerivedPullback (κ.vcomp p) hX hY).map ((DerivedCategory.TStructure.t.truncGEπ (-1)).app L))) ≫ (((DerivedCategory.TStructure.t (C := DifferentialStackModules Y)).truncGE (-1)).map ((dmStackDerivedPullback (κ.vcomp p) hX hY).map ((DerivedCategory.TStructure.t.truncGEπ (-1)).app ((DerivedCategory.TStructure.t.truncGE (-1)).obj L))))),
          ← Category.assoc (dmTruncatedPullback (κ.vcomp p) hX hY φ) (((DerivedCategory.TStructure.t (C := DifferentialStackModules Y)).truncGE (-1)).map ((dmStackDerivedPullback (κ.vcomp p) hX hY).map ((DerivedCategory.TStructure.t.truncGEπ (-1)).app L))) (((DerivedCategory.TStructure.t (C := DifferentialStackModules Y)).truncGE (-1)).map ((dmStackDerivedPullback (κ.vcomp p) hX hY).map ((DerivedCategory.TStructure.t.truncGEπ (-1)).app ((DerivedCategory.TStructure.t.truncGE (-1)).obj L)))), hcompκp,
          Category.assoc ((dmStackDerivedPullback (κ.vcomp p) hX hY).map φ) ((DerivedCategory.TStructure.t.truncGEπ (-1)).app _) (((DerivedCategory.TStructure.t (C := DifferentialStackModules Y)).truncGE (-1)).map ((dmStackDerivedPullback (κ.vcomp p) hX hY).map ((DerivedCategory.TStructure.t.truncGEπ (-1)).app ((DerivedCategory.TStructure.t.truncGE (-1)).obj L)))), hnatκp2,
          ← Category.assoc ((dmStackDerivedPullback (κ.vcomp p) hX hY).map φ) ((dmStackDerivedPullback (κ.vcomp p) hX hY).map ((DerivedCategory.TStructure.t.truncGEπ (-1)).app ((DerivedCategory.TStructure.t.truncGE (-1)).obj L))) ((DerivedCategory.TStructure.t.truncGEπ (-1)).app _), ← Functor.map_comp]

end HodgeAtoms

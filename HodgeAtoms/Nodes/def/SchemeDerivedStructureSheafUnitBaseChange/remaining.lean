module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».SchemeDerivedPushforwardBaseChange
public import HodgeAtoms.Nodes.«def».SchemeDerivedStructureSheafUnit
import HodgeAtoms.Nodes.«def».SchemeDerivedStructureSheafUnit.api.derivedPullbackSquareStructureSheafIso

public noncomputable section

open CategoryTheory

namespace AlgebraicGeometry.Scheme.Modules

universe u

attribute [local instance] HasDerivedCategory.standard

set_option quotPrecheck false in
local notation "L[" f "]" =>
  @Functor.totalLeftDerived _ _ _ _ _ _
    (Functor.mapHomologicalComplex (pullback f) (ComplexShape.up ℤ) ⋙ DerivedCategory.Q)
    DerivedCategory.Q
    (HomologicalComplex.quasiIso _ (ComplexShape.up ℤ))
    _
    (hasAbsoluteLeftDerivedPullback f).choose
set_option quotPrecheck false in
local notation "R[" f "]" =>
  Stacks.Duality.derivedPushforward f

/-- Given the unit identity for the base-change mate at the structure sheaf, the pulled-back
expanded structure-sheaf unit followed by base change agrees with the expanded unit of the other
morphism after the canonical identifications. -/
@[blueprint "scheme_derived_structure_sheaf_unit_base_change_remaining"]
theorem derivedStructureSheafUnit_baseChange_remaining {X Y X' Y' : Scheme.{u}}
    (f : X ⟶ Y) (f' : X' ⟶ Y') (g : Y' ⟶ Y) (g' : X' ⟶ X)
    (comm : CommSq g' f' f g)
    (hunit : L[g].map ((derivedAdjunction f).unit.app (derivedStructureSheaf Y)) ≫
        (derivedPushforwardBaseChange f f' g g' comm).app (L[f].obj (derivedStructureSheaf Y)) =
      (derivedAdjunction f').unit.app (L[g].obj (derivedStructureSheaf Y)) ≫
        R[f'].map ((derivedPullbackSquareIso f f' g g' comm).hom.app (derivedStructureSheaf Y))) :
    L[g].map ((derivedAdjunction f).unit.app (derivedStructureSheaf Y) ≫
        R[f].map (derivedPullbackStructureSheafIso f).hom) ≫
        (derivedPushforwardBaseChange f f' g g' comm).app (derivedStructureSheaf X) ≫
        R[f'].map (derivedPullbackStructureSheafIso g').hom =
      (derivedPullbackStructureSheafIso g).hom ≫
        ((derivedAdjunction f').unit.app (derivedStructureSheaf Y') ≫
          R[f'].map (derivedPullbackStructureSheafIso f').hom) := by
  let α := derivedPullbackSquareIso f f' g g' comm
  let β := derivedPushforwardBaseChange f f' g g' comm
  let a := (derivedPullbackStructureSheafIso f).hom
  let b := (derivedPullbackStructureSheafIso g).hom
  let a' := (derivedPullbackStructureSheafIso f').hom
  let b' := (derivedPullbackStructureSheafIso g').hom
  have hn : L[g].map (R[f].map a) ≫ β.app (derivedStructureSheaf X) =
      β.app (L[f].obj (derivedStructureSheaf Y)) ≫ R[f'].map (L[g'].map a) :=
    β.naturality a
  have hs : α.hom.app (derivedStructureSheaf Y) ≫ L[g'].map a ≫ b' =
      L[f'].map b ≫ a' := by
    rw [← derivedPullbackSquareStructureSheafIso f f' g g' comm]
    exact α.hom_inv_id_app_assoc _ _
  have hu : (derivedAdjunction f').unit.app (L[g].obj (derivedStructureSheaf Y)) ≫
      R[f'].map (L[f'].map b) =
      b ≫ (derivedAdjunction f').unit.app (derivedStructureSheaf Y') :=
    ((derivedAdjunction f').unit.naturality b).symm
  change L[g].map ((derivedAdjunction f).unit.app (derivedStructureSheaf Y) ≫
      R[f].map a) ≫ β.app (derivedStructureSheaf X) ≫ R[f'].map b' =
    b ≫ ((derivedAdjunction f').unit.app (derivedStructureSheaf Y') ≫ R[f'].map a')
  rw [Functor.map_comp, Category.assoc, ← Category.assoc (L[g].map (R[f].map a)),
    hn, Category.assoc, ← Category.assoc (L[g].map ((derivedAdjunction f).unit.app _)),
    hunit, Category.assoc, ← Functor.map_comp, ← Functor.map_comp, hs,
    Functor.map_comp, ← Category.assoc, hu, Category.assoc]

end AlgebraicGeometry.Scheme.Modules

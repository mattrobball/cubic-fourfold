module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.AffineScheme
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback
public import Mathlib.AlgebraicGeometry.Pullbacks

public section

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits

namespace HodgeAtoms.Stack

universe u

/-- A groupoid object in schemes, specified by its source, target, unit,
inverse, composition, and the groupoid laws. The pullback in `composition` is
formed from `target` and `source`, so it parametrizes composable arrows. -/
@[blueprint "affine_scheme_groupoid"]
structure AffineSchemeGroupoid (V R : Scheme.{u}) where
  source : R ⟶ V
  target : R ⟶ V
  unit : V ⟶ R
  inverse : R ⟶ R
  composition : pullback target source ⟶ R
  unit_source : unit ≫ source = 𝟙 V
  unit_target : unit ≫ target = 𝟙 V
  inverse_source : inverse ≫ source = target
  inverse_target : inverse ≫ target = source
  composition_source : composition ≫ source = pullback.fst target source ≫ source
  composition_target : composition ≫ target = pullback.snd target source ≫ target
  left_unit {T : Scheme.{u}} (f : T ⟶ R) :
      pullback.lift (f ≫ source ≫ unit) f
        (by simp [Category.assoc, unit_target]) ≫ composition = f
  right_unit {T : Scheme.{u}} (f : T ⟶ R) :
      pullback.lift f (f ≫ target ≫ unit)
        (by simp [Category.assoc, unit_source]) ≫ composition = f
  left_inverse {T : Scheme.{u}} (f : T ⟶ R) :
      pullback.lift f (f ≫ inverse)
        (by simp [Category.assoc, inverse_source]) ≫ composition =
          f ≫ source ≫ unit
  right_inverse {T : Scheme.{u}} (f : T ⟶ R) :
      pullback.lift (f ≫ inverse) f
        (by simp [Category.assoc, inverse_target]) ≫ composition =
          f ≫ target ≫ unit
  associativity {T : Scheme.{u}} (f g h : T ⟶ R)
      (hfg : f ≫ target = g ≫ source)
      (hgh : g ≫ target = h ≫ source) :
      pullback.lift (pullback.lift f g hfg ≫ composition) h
        (by simpa [Category.assoc, composition_target] using hgh) ≫ composition =
      pullback.lift f (pullback.lift g h hgh ≫ composition)
        (by simpa [Category.assoc, composition_source] using hfg) ≫ composition

end HodgeAtoms.Stack

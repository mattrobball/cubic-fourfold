module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Curves.PointedPrestable.Basic
public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Basic
public import TauCeti.AlgebraicGeometry.IdealSheaf.Module
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Section
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Invertible
import TauCeti.AlgebraicGeometry.Morphisms.Separated

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

open TauCeti.AlgebraicGeometry

/-- The sum of the markings of a pointed prestable family is an effective Cartier divisor. -/
theorem markingIdeal_isEffectiveCartier {S : Scheme.{u}} {n : ℕ} (P : PointedPrestableFamily S n) :
    (∏ j, (P.marking j).ker).IsEffectiveCartier := by
  refine TauCeti.isEffectiveCartier_prod fun j _ => ?_
  have : PrestableFamily P.toBase := P.prestableFamily
  have : IsClosedImmersion (P.marking j) :=
    (P.marking j).isClosedImmersion_of_comp_eq_id (P.marking_comp_toBase j)
  exact Scheme.Hom.isEffectiveCartier_ker_of_comp_eq_id (P.marking j) (P.marking_comp_toBase j)
    P.toBase.smoothLocus (P.range_marking_subset_smoothLocus j)

/-- The ideal sheaf of the sum of the markings is finitely presented. -/
theorem markingIdeal_isFinitePresentation {S : Scheme.{u}} {n : ℕ} (P : PointedPrestableFamily S n) :
    (∏ j, (P.marking j).ker).sheaf.IsFinitePresentation := by
  have := (markingIdeal_isEffectiveCartier P).isInvertible_sheaf
  exact Scheme.Modules.isFinitePresentation_of_isInvertible _

end HodgeAtoms.Stack

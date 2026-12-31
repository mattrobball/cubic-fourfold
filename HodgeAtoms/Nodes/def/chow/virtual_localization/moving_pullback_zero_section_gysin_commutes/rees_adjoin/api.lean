module

public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_zero_section_gysin_commutes.rees_adjoin
import all HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_zero_section_gysin_commutes.rees_adjoin

public section

set_option quotPrecheck false

open LaurentPolynomial Ideal.extendedReesAlgebra

namespace HodgeAtoms

universe u v

variable {R : Type u} [CommRing R]

/-- The defining equation of `reesTowerIdeal`: it is the sum of `I.map C` and the span of the
variables. -/
theorem reesTowerIdeal_eq (I : Ideal R) (ι : Type v) [Fintype ι] :
    reesTowerIdeal I ι =
      I.map (MvPolynomial.C : R →+* MvPolynomial ι R) ⊔
        Ideal.span (Set.range fun i : ι => (MvPolynomial.X i : MvPolynomial ι R)) := by
  rfl

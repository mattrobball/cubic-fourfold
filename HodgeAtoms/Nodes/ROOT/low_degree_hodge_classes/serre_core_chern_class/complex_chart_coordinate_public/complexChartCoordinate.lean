module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.Projective

@[expose] public section

noncomputable section

open AlgebraicGeometry

attribute [local instance] MvPolynomial.gradedAlgebra

namespace HodgeAtoms

/-- The regular function `x_j / x_k` on the standard chart `{x_k ≠ 0}` of projective
`n`-space over an arbitrary commutative ring `R`: the universal chart coordinate over the
integers, carried to coefficients `R` by the graded coefficient map along `Int.castRingHom R`.
The integral model is in universe 0 because it is built over `ℤ`; the target ring `R` may be
in any universe. -/
@[blueprint "ROOT.low_degree_hodge_classes.serre_core_chern_class.complex_chart_coordinate"]
def complexChartCoordinate {n : ℕ} {R : Type*} [CommRing R] (k j : Fin (n + 1)) :
    HomogeneousLocalization.Away (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R)
      (MvPolynomial.X k) :=
  let f : ULift.{0} ℤ →+* R := (Int.castRingHom R).comp ULift.ringEquiv.toRingHom
  let φ : ComplexProjectiveSpace.UniversalGrading.{0} n →+*ᵍ
      MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R :=
    { toRingHom := MvPolynomial.map f
      map_mem := fun {d x} hx => (MvPolynomial.mem_homogeneousSubmodule d _).2
        (((MvPolynomial.mem_homogeneousSubmodule d x).1 hx).map f) }
  (MvPolynomial.map_X f k : φ (MvPolynomial.X k) = MvPolynomial.X k) ▸
    HomogeneousLocalization.Away.map φ (MvPolynomial.X k)
      (ComplexProjectiveSpace.chartCoordinate.{0} k j)


end HodgeAtoms

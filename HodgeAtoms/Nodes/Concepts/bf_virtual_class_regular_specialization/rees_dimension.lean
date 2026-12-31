module

public import HodgeAtoms.Nodes.Concepts.vistoli_affine_cone_boundary.DoubleReesDim
public import TauCeti.AlgebraicGeometry.Scheme.LocalDimension

public section
open TauCeti AlgebraicGeometry Order
namespace HodgeAtoms.Stack
open HodgeAtoms.doubleExtRees

/-- The sum of dimension and codimension at a point of the integral
double deformation is the original dimension plus two. -/
theorem regularSpecialization_reesDimension (k₀ : Type) [Field k₀] {R : Type} [CommRing R]
    [IsDomain R] [Algebra k₀ R] [Algebra.FiniteType k₀ R] (I J : Ideal R)
    (n₀ : ℕ) (hRpure : IsPureDimensional n₀ (PrimeSpectrum R)) :
    let Y := Spec (.of (doubleExtRees I J))
    ∀ (p : Y ⟶ Spec (.of k₀)) [LocallyOfFiniteType p] (x : Y),
      (coheight x : WithBot ℕ∞) + height x = ((n₀ + 2 : ℕ) : WithBot ℕ∞) := by
  intro Y p hp x
  have LaurentPolynomial_isPureDimensional
      {k A : Type} [Field k] [CommRing A]
      [Algebra k A] [Algebra.FiniteType k A] {d : ℕ}
      (hA : IsPureDimensional d (PrimeSpectrum A)) :
      IsPureDimensional (d + 1) (PrimeSpectrum (LaurentPolynomial A)) := by
    have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing k A
    have : Algebra.FiniteType k (Polynomial A) :=
      Algebra.FiniteType.trans (S := A)
        (inferInstance : Algebra.FiniteType k A) inferInstance
    have hpoly := HodgeAtoms.polynomial_isPureDimensional (R := A) hA
    exact (HodgeAtoms.localizationAway_isPureDimensional_iff
      (k := k) (R := Polynomial A) (S := LaurentPolynomial A)
      (Polynomial.X) (Polynomial.X_mem_nonZeroDivisors) (d + 1)).mpr hpoly
  have : IsNoetherianRing R := Algebra.FiniteType.isNoetherianRing k₀ R
  have hL1 := LaurentPolynomial_isPureDimensional (k := k₀) (A := R) hRpure
  have : Algebra.FiniteType k₀ (LaurentPolynomial R) :=
    Algebra.FiniteType.trans (S := R)
      (inferInstance : Algebra.FiniteType k₀ R)
      (Stacks.LaurentPolynomial.finiteType R)
  have hL2 := LaurentPolynomial_isPureDimensional (k := k₀)
    (A := LaurentPolynomial R) hL1
  -- Transfer from the iterated Laurent ring to `AddMonoidAlgebra R (ℤ × ℤ)`.
  have hAdd : IsPureDimensional (n₀ + 2)
      (PrimeSpectrum (AddMonoidAlgebra R (ℤ × ℤ))) := by
    refine (Homeomorph.isPureDimensional_iff (PrimeSpectrum.homeomorphOfRingEquiv
      (AddMonoidAlgebra.curryRingEquiv (R := R) (M := ℤ) (N := ℤ)).symm)).mp ?_
    simpa using hL2
  -- Inverting both parameters recovers the Laurent ring.
  let B := doubleExtRees I J
  letI : Algebra k₀ B :=
    ((algebraMap R B).comp (algebraMap k₀ R)).toAlgebra
  have : IsScalarTower k₀ R B := IsScalarTower.of_algebraMap_eq' rfl
  have : Algebra.FiniteType k₀ B :=
    Algebra.FiniteType.trans (S := R)
      (inferInstance : Algebra.FiniteType k₀ R)
      (doubleExtRees.finiteType I J)
  have hBpure : IsPureDimensional (n₀ + 2) (PrimeSpectrum B) := by
    have : IsLocalization.Away (u I J * v I J) (AddMonoidAlgebra R (ℤ × ℤ)) :=
      isLocalization_uv I J
    exact (HodgeAtoms.localizationAway_isPureDimensional_iff
      (k := k₀) (R := B) (S := AddMonoidAlgebra R (ℤ × ℤ))
      (u I J * v I J) (isRegular_uv I J).mem_nonZeroDivisors
      (n₀ + 2)).mp hAdd
  letI : Y.Over (Spec (.of k₀)) := ⟨p⟩
  have : LocallyOfFiniteType (Y ↘ Spec (.of k₀)) := hp
  exact (TauCeti.AlgebraicGeometry.coheight_add_height_eq_topologicalKrullDim k₀ x).trans
    (isPureDimensional_iff_topologicalKrullDim_eq.mp hBpure)

end HodgeAtoms.Stack

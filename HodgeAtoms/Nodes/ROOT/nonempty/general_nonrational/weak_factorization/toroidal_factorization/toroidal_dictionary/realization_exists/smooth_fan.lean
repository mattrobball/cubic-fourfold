module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import TauCeti.Geometry.Toric.Algebraic.Fan.Over
public import TauCeti.Geometry.Toric.Algebraic.Regular
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.toroidal_dictionary.subdivision_of_morphism.chart_local_subdivision_private.helpers_1
import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Reductive.Over

/-!
# The toric scheme of a regular fan is smooth

The chart of a regular cone is the product of an affine space and a torus.
-/

public section

open AlgebraicGeometry CategoryTheory TauCeti.Toric

open scoped TensorProduct

namespace HodgeAtoms

/-- The coordinate ring of the chart of a regular cone is a smooth algebra over the complex numbers. -/
private theorem algebraSmooth_affineCoordinateRing {N V : Type} [AddCommGroup N] [AddCommGroup V]
    [Module ℝ V] {i : N →+ V} (hi : IsIntegralLattice i) {σ : PointedCone ℝ V}
    (hσ : IsRegularCone i σ) : Algebra.Smooth ℂ (affineCoordinateRing hi σ) := by
  have : Finite (ToricRay σ) := ToricRay.finite_of_fg hσ.fg
  let : Fintype (ToricRay σ) := Fintype.ofFinite _
  obtain ⟨m, E, -⟩ := ChartLocalSubdivision.regular_affine_toric_algEquiv_mvPolynomial_tensor_torus hi hσ
  have h1 : Algebra.Smooth ℂ (AddMonoidAlgebra ℂ (Fin m →₀ ℤ)) :=
    have := TauCeti.SplitTorus.algebraSmooth_coordinateRing ℂ (Fin m)
    Algebra.Smooth.of_equiv (AddMonoidAlgebra.toMultiplicativeAlgEquiv ℂ ℂ (Fin m →₀ ℤ)).symm
  have h2 : Algebra.Smooth ℂ (MvPolynomial (ToricRay σ) ℂ ⊗[ℂ] AddMonoidAlgebra ℂ (Fin m →₀ ℤ)) :=
    Algebra.Smooth.comp ℂ (MvPolynomial (ToricRay σ) ℂ) _
  exact Algebra.Smooth.of_equiv E.symm

/-- The toric scheme of a regular fan is smooth over the complex numbers. -/
theorem smooth_algebraicRealizationStructureMap {N V : Type} [AddCommGroup N] [AddCommGroup V]
    [Module ℝ V] {i : N →+ V} (Φ : TauCeti.Toric.Fan i) (hΦ : Φ.IsRegular) :
    Smooth Φ.algebraicRealizationStructureMap := by
  have : IsZariskiLocalAtSource @Smooth.{0} := HasRingHomProperty.instIsZariskiLocalAtSource
  have key (σ : Φ.cones) : Smooth (Φ.affineToricChartι σ ≫ Φ.algebraicRealizationStructureMap) := by
    have h := algebraSmooth_affineCoordinateRing Φ.lattice (Fan.isRegular_iff.1 hΦ _ σ.2)
    rw [Fan.affineToricChartι_comp_algebraicRealizationStructureMap]
    exact (HasRingHomProperty.Spec_iff (P := @Smooth)).mpr (RingHom.smooth_algebraMap.mpr h)
  exact (IsZariskiLocalAtSource.iff_of_openCover (P := @Smooth.{0}) Φ.affineToricOpenCover).2 key

end HodgeAtoms

module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.degeneration_geometry_exists.fixed_components_fixed_characterization.pl_chart_poly
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.degeneration_geometry_exists.fixed_components_fixed_characterization.prod_chart_ring
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.degeneration_geometry_exists.fixed_components_fixed_characterization.tensor_polynomial

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory MvPolynomial
open scoped AlgebraicGeometry MonObj TensorProduct
open _root_.AlgebraicGeometry

namespace HodgeAtoms

attribute [local instance] MvPolynomial.gradedAlgebra

set_option quotPrecheck false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "PL" => Over.mk (ProjectiveSpace.toBase (Fin 2) S)
set_option hygiene false in
local notation "𝒜" => homogeneousSubmodule (Fin 2) (ULift.{0} ℤ)
set_option hygiene false in
local notation "π₂" => pullback.snd (terminal.from S) (terminal.from (Proj 𝒜))
set_option hygiene false in
local notation "D0" => π₂ ⁻¹ᵁ Proj.basicOpen 𝒜 (MvPolynomial.X (0 : Fin 2))
local notation "UA[" XX "," AA "]" =>
  (pullback.fst (XX).hom (PL).hom) ⁻¹ᵁ (AA).1 ⊓ (pullback.snd (XX).hom (PL).hom) ⁻¹ᵁ D0

/-- The chart coordinate `s = X₁/X₀` is transcendental over `ℂ`, for the algebra structure
coming from the structure morphism to `Spec ℂ`. -/
theorem plChartS0_aeval_bijective_prod :
    letI : Algebra ℂ Γ((PL).left, D0) := prodChartAlgebraD0
    Function.Bijective (Polynomial.aeval plChartS0 : Polynomial ℂ →ₐ[ℂ] Γ((PL).left, D0)) := by
  have hAlg : plChartAlgebra = prodChartAlgebraD0 := by
    apply IsScalarTower.Algebra.ext
    intro c x
    change (haveI := plChartAlgebra; c • x) =
      (haveI := prodChartAlgebraD0; c • x)
    rw [@Algebra.smul_def ℂ Γ((PL).left, D0) _ _ plChartAlgebra c x,
      @Algebra.smul_def ℂ Γ((PL).left, D0) _ _ prodChartAlgebraD0 c x,
      prodChartAlgebraMapEq c]
  have h : Function.Bijective
      (@Polynomial.aeval ℂ Γ((PL).left, D0) _ _ plChartAlgebra plChartS0) :=
    plChartS0_aeval_bijective
  rw [hAlg] at h
  exact h

/-- The sections on the product chart `UA` form the polynomial ring in one variable over
`Γ(X, A)`, with variable the chart coordinate `s`. -/
noncomputable def prodChartPolyEquiv (X : Over S) (A : X.left.affineOpens) :
    Γ((X ⊗ PL).left, UA[X,A]) ≃+* Polynomial Γ(X.left, A.1) := by
  let eS : Polynomial ℂ ≃ₐ[ℂ] Γ((PL).left, D0) := by
    exact AlgEquiv.ofBijective (Polynomial.aeval plChartS0) plChartS0_aeval_bijective_prod
  exact (prodChartRingIso X A).trans
    (((Algebra.TensorProduct.congr (AlgEquiv.refl : Γ(X.left, A.1) ≃ₐ[ℂ] Γ(X.left, A.1))
      eS).symm.toRingEquiv).trans (tensorPolynomialEquiv Γ(X.left, A.1)))

end HodgeAtoms

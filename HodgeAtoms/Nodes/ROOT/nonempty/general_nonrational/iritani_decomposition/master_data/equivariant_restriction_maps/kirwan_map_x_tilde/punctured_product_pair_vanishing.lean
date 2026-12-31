module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicTopology.Cohomology.ConnectedMap
public import TauCeti.AlgebraicTopology.Cohomology.ProdThomPair.Basic
public import TauCeti.Analysis.InnerProductSpace.Euclidean.Space

@[expose] public section

universe u

open CategoryTheory

namespace HodgeAtoms

/-- The relative cohomology of a punctured complex vector-space product pair vanishes below the
real codimension of the punctured factor's origin. -/
@[blueprint "punctured_product_pair_vanishing"]
theorem puncturedProductPair_relativeCohomology_isZero {R : Type u} [CommRing R]
    (M : ModuleCat.{u} R) (Y : Type u) [TopologicalSpace Y] (k n : ℕ)
    (hn : n ≤ 2 * k + 1) :
    Limits.IsZero ((TauCeti.prodThomPair Y
      (ULift (EuclideanSpace ℂ (Fin (k + 1))))).singularCohomology (ModuleCat.of R R) R M n) := by
  apply TauCeti.isZero_singularCohomology_prodThomPair
  have hrank : Module.finrank ℝ (ULift (EuclideanSpace ℂ (Fin (k + 1)))) = 2 * (k + 1) := by
    rw [finrank_ulift, TauCeti.finrank_real_euclideanSpace_complex]
    omega
  omega

end HodgeAtoms

module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.finite_model_last_point_locus
public import TauCeti.AlgebraicTopology.Cohomology.ConnectedMap
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.finite_model_last_point_pair_excision
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.punctured_product_pair_vanishing
public import Mathlib.Algebra.Category.ModuleCat.Algebra
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod

@[expose] public section

open CategoryTheory

universe u

namespace HodgeAtoms

/-- The singular cohomology of `Y_{k+1}` relative to the complement of the last-point locus
vanishes in degrees at most `2 * k + 1`: by excision it is the cohomology of
`(ℂ^(k+1) × Y, (ℂ^(k+1) ∖ {0}) × Y)`. -/
@[blueprint "finite_model_last_point_relative_vanishing"]
theorem finiteModelLastPoint_relativeCohomology_isZero {R : Type u} [CommRing R]
    (M : ModuleCat.{u} R) (Y : Type u) [TopologicalSpace Y] [MulAction ℂˣ Y]
    [ContinuousSMul ℂˣ Y] (k n : ℕ) (hn : n ≤ 2 * k + 1) :
    Limits.IsZero ((TopPair.ofSubset (X := borelApproximation Y (k + 1))
      (finiteModelLastPointLocus Y (k + 1))ᶜ).singularCohomology (ModuleCat.of R R) R M n) := by
  let P := TopPair.ofSubset (X := borelApproximation Y (k + 1))
    (finiteModelLastPointLocus Y (k + 1))ᶜ
  let Q := TauCeti.prodThomPair Y (ULift (EuclideanSpace ℂ (Fin (k + 1))))
  have hQ : Limits.IsZero
      (Q.singularCohomology (ModuleCat.of R R) R M n) :=
    puncturedProductPair_relativeCohomology_isZero M Y k n hn
  obtain ⟨hPQ⟩ := finiteModelLastPointPair_excision M Y k n
  simpa [P] using (Limits.IsZero.of_iso hQ hPQ)

end HodgeAtoms

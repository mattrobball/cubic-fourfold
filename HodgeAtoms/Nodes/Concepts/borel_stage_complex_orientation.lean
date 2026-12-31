module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Geometry.Manifold.Instances.ComplexProjectiveSpace.Basic
public import HodgeConjecture.Definitions.AlgebraicTopology.Singular.Cohomology
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.FundamentalClass
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.finite_model_projection_public.finiteModelProjectiveProjection
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.integration.integral_complex_fundamental_class_public.chartLocalClass
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod

public noncomputable section

open CategoryTheory AlgebraicTopology.Singular
open scoped Manifold ContDiff

namespace HodgeAtoms

/-- Normalize integration on the finite Borel base by the complex projective
orientation, using its local generator even in dimension zero. -/
@[blueprint "borel_stage_complex_orientation"]
def BorelStageComplexOrientation (s : ℕ)
    [T2Space (borelApproximation PUnit s)] [CompactSpace (borelApproximation PUnit s)]
    [ChartedSpace (Fin (2 * s) → ℝ) (borelApproximation PUnit s)]
    (o : TauCeti.HomologicalOrientation (borelApproximation PUnit s) (Fin (2 * s) → ℝ) (2 * s)) : Prop :=
  let p := TopCat.ofHom (finiteModelProjectiveProjection PUnit s)
  let z := (TauCeti.uliftIntHomologyIso (borelApproximation PUnit s) (2 * s)).hom
    (o.fundamentalClass (Module.finrank_fin_fun ℝ))
  ∀ (y : TauCeti.ComplexProjectiveSpace s)
    (φ : OpenPartialHomeomorph (TauCeti.ComplexProjectiveSpace s) (Fin s → ℂ)),
    φ ∈ IsManifold.maximalAtlas 𝓘(ℂ, Fin s → ℂ) ω (TauCeti.ComplexProjectiveSpace s) →
    ∀ hy : y ∈ φ.source,
      (relativeHomologyProjection ℤ (pointComplementPair y) (2 * s)).hom
        (homologyMap ℤ (2 * s) p z) = chartLocalClass s φ y hy

end HodgeAtoms

module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.integration
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.Manifold
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.ProjectiveCompact
public import Mathlib.LinearAlgebra.BilinearForm.Basic
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_operator.restricted_product.complex_betti_transport_public.complexBettiCompare
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.cup_power.graded_cohomology_ring_public.singularCohomologyGAlgebra

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicTopology.Singular
open scoped DirectSum Manifold ContDiff

namespace HodgeAtoms

/-- The Poincaré cup-product pairing on the graded Tau Ceti complex singular cohomology of the
complex points of a smooth connected projective variety `Y` of complex dimension `N`, obtained by
multiplying in the graded cohomology ring and integrating. The degreewise comparison to
HodgeConjecture cohomology is `HodgeAtoms.complexBettiCompare`. -/
@[blueprint "HodgeAtoms.tauCetiPoincarePairing"]
noncomputable def tauCetiPoincarePairing (N : ℕ)
    (Y : Over (Spec (CommRingCat.of ℂ)))
    [SmoothOfRelativeDimension N Y.hom]
    [IsProjective Y.hom] [ConnectedSpace Y.left] :
    LinearMap.BilinMap ℂ
      (DirectSum ℕ (fun k =>
        (TopCat.of (ComplexPoint Y)).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) k)) ℂ :=
  let H : ℕ → Type := fun k =>
    (TopCat.of (ComplexPoint Y)).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) k
  let int : DirectSum ℕ H →ₗ[ℂ] ℂ :=
    (integration N Y).comp
      (DirectSum.lmap (fun k => (complexBettiCompare (TopCat.of (ComplexPoint Y)) k).toLinearMap))
  LinearMap.compr₂ (LinearMap.mul ℂ (DirectSum ℕ H)) int

end HodgeAtoms

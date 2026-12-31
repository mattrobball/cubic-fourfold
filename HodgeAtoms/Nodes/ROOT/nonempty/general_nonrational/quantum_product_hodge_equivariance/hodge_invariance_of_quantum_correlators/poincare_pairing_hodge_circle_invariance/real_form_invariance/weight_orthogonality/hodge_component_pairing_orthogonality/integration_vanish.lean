module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.integration
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.ProjectiveCompact

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicTopology.Singular
open scoped Manifold ContDiff

namespace HodgeAtoms

/-- Integration vanishes off top degree. -/
@[blueprint "ROOT.nonempty.general_nonrational.quantum_product_hodge_equivariance.hodge_invariance_of_quantum_correlators.poincare_pairing_hodge_circle_invariance.real_form_invariance.weight_orthogonality.hodge_component_pairing_orthogonality.integration_vanish"]
theorem integrationVanish
    (N : ℕ)
    (Y : Over (Spec (CommRingCat.of ℂ)))
    [SmoothOfRelativeDimension N Y.hom]
    [IsProjective Y.hom]
    [ConnectedSpace Y.left] :
    let X := ComplexPoint Y
    let T := TopCat.of X
    ∀ (K : ℕ) (c : Cohomology ℂ T K), K ≠ 2 * N → (integration N Y) (DirectSum.of (fun k => Cohomology ℂ T k) K c) = 0 := by
  intro X T K c hK
  simp [integration, DirectSum.component, DirectSum.of, DFinsupp.lapply,
    DFinsupp.singleAddHom, DFinsupp.single_apply, hK]

end HodgeAtoms

module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.de_rham_class
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.tau_ceti_poincare_pairing
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.Manifold
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.ProjectiveCompact
public import Mathlib.LinearAlgebra.BilinearForm.Basic

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_product_hodge_equivariance.hodge_invariance_of_quantum_correlators.poincare_pairing_hodge_circle_invariance.real_form_invariance.weight_orthogonality.hodge_component_pairing_orthogonality.off_top_degree
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_product_hodge_equivariance.hodge_invariance_of_quantum_correlators.poincare_pairing_hodge_circle_invariance.real_form_invariance.weight_orthogonality.hodge_component_pairing_orthogonality.top_degree_weight_mismatch

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicTopology.Singular
open scoped Manifold ContDiff TauCeti.ComplexManifold

namespace HodgeAtoms

/-- On a smooth connected projective complex variety `Y` of complex dimension `N`, the Poincaré
pairing `(x, y) = ∫_Y (x ∪ y)` on total singular cohomology `H*(Y(ℂ), ℂ)` vanishes on pairs of
Hodge components `H^{p,q}(Y)` and `H^{r,s}(Y)` whenever `(p - q) + (r - s) ≠ 0`. -/
@[blueprint "ROOT.nonempty.general_nonrational.quantum_product_hodge_equivariance.hodge_invariance_of_quantum_correlators.poincare_pairing_hodge_circle_invariance.real_form_invariance.weight_orthogonality.hodge_component_pairing_orthogonality"]
theorem hodge_component_pairing_orthogonality
    (N : ℕ)
    (Y : Over (Spec (CommRingCat.of ℂ)))
    [SmoothOfRelativeDimension N Y.hom]
    [IsProjective Y.hom]
    [ConnectedSpace Y.left] :
    let X := ComplexPoint Y
    let T := TopCat.of X
    let H : ℕ → Type := fun k =>
      T.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) k
    let B : LinearMap.BilinMap ℂ (DirectSum ℕ H) ℂ :=
      tauCetiPoincarePairing N Y
    let hodge : ℤ → ℤ → Submodule ℂ (DirectSum ℕ H) := fun p q =>
      if 0 ≤ p ∧ 0 ≤ q then
        ((deRhamClass (E := Fin N → ℂ) X).2 p.toNat q.toNat).map
          (DirectSum.lof ℂ ℕ H (p.toNat + q.toNat))
      else
        ⊥
    ∀ (p q r s : ℤ) (x : DirectSum ℕ H) (y : DirectSum ℕ H),
      x ∈ hodge p q → y ∈ hodge r s → (p - q) + (r - s) ≠ 0 → B x y = 0 := by
  intro X T H B hodge p q r s x y hx hy hw
  by_cases htop : p + q + r + s = 2 * (N : ℤ)
  · exact topDegreeWeightMismatchPairing N Y p q r s x y hx hy htop hw
  · exact offTopPairing N Y p q r s x y hx hy htop

end HodgeAtoms

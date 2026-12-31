module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.de_rham_class
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.tau_ceti_poincare_pairing
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.tau_ceti_poincare_pairing.api
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.Manifold
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.ProjectiveCompact
public import Mathlib.LinearAlgebra.BilinearForm.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_product_hodge_equivariance.hodge_invariance_of_quantum_correlators.poincare_pairing_hodge_circle_invariance.real_form_invariance.weight_orthogonality.hodge_component_pairing_orthogonality.integration_vanish

public section

open CategoryTheory AlgebraicGeometry AlgebraicTopology.Singular
open scoped Manifold ContDiff TauCeti.ComplexManifold

namespace HodgeAtoms


/-- The Poincaré pairing vanishes on Hodge components whose total degree is not top degree. -/
@[blueprint "ROOT.nonempty.general_nonrational.quantum_product_hodge_equivariance.hodge_invariance_of_quantum_correlators.poincare_pairing_hodge_circle_invariance.real_form_invariance.weight_orthogonality.hodge_component_pairing_orthogonality.off_top_degree"]
theorem offTopPairing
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
    ∀ (p q r s : ℤ) (x y : DirectSum ℕ H),
      x ∈ hodge p q → y ∈ hodge r s →
      p + q + r + s ≠ 2 * (N : ℤ) → B x y = 0 := by
  classical
  intro X T H B hodge p q r s x y hx hy hdeg
  by_cases hpq : 0 ≤ p ∧ 0 ≤ q
  · by_cases hrs : 0 ≤ r ∧ 0 ≤ s
    · simp only [hodge, ite_eq_left hpq] at hx
      simp only [hodge, ite_eq_left hrs] at hy
      obtain ⟨a, _, rfl⟩ := hx
      obtain ⟨b, _, rfl⟩ := hy
      rw [DirectSum.lof_eq_of, DirectSum.lof_eq_of]
      dsimp only [B]
      rw [tauCetiPoincarePairing_apply, DirectSum.of_mul_of, DirectSum.lmap_of]
      apply integrationVanish N Y
      omega
    · have hy0 : y = 0 := by simpa [hodge, hrs] using hy
      simp [hy0]
  · have hx0 : x = 0 := by simpa [hodge, hpq] using hx
    simp [hx0]

end HodgeAtoms

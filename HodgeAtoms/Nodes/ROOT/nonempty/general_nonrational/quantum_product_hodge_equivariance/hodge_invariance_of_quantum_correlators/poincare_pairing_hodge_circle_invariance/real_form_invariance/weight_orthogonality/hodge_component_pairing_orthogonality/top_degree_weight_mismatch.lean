module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.de_rham_class
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.tau_ceti_poincare_pairing
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.Manifold
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.ProjectiveCompact
public import Mathlib.LinearAlgebra.BilinearForm.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.tau_ceti_poincare_pairing.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_product_hodge_equivariance.hodge_invariance_of_quantum_correlators.poincare_pairing_hodge_circle_invariance.real_form_invariance.weight_orthogonality.hodge_component_pairing_orthogonality.cup_zero

public section

open CategoryTheory AlgebraicGeometry AlgebraicTopology.Singular
open scoped Manifold ContDiff TauCeti.ComplexManifold

namespace HodgeAtoms


/-- In top degree, the Poincaré pairing vanishes when the Hodge weights do not match. -/
@[blueprint "ROOT.nonempty.general_nonrational.quantum_product_hodge_equivariance.hodge_invariance_of_quantum_correlators.poincare_pairing_hodge_circle_invariance.real_form_invariance.weight_orthogonality.hodge_component_pairing_orthogonality.top_degree_weight_mismatch"]
theorem topDegreeWeightMismatchPairing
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
      p + q + r + s = 2 * (N : ℤ) →
      (p - q) + (r - s) ≠ 0 → B x y = 0 := by
  classical
  intro X T H B hodge p q r s x y hx hy hdeg hweight
  by_cases hpq : 0 ≤ p ∧ 0 ≤ q
  · by_cases hrs : 0 ≤ r ∧ 0 ≤ s
    · simp only [hodge, ite_eq_left hpq] at hx
      simp only [hodge, ite_eq_left hrs] at hy
      obtain ⟨a, ha, rfl⟩ := hx
      obtain ⟨b, hb, rfl⟩ := hy
      have hgt : p.toNat + r.toNat > N ∨ q.toNat + s.toNat > N := by omega
      have hcup := cupZero (E := Fin N → ℂ) X p.toNat q.toNat r.toNat s.toNat
        a ha b hb N (by simp) hgt
      rw [DirectSum.lof_eq_of, DirectSum.lof_eq_of]
      dsimp only [B]
      rw [tauCetiPoincarePairing_apply, DirectSum.of_mul_of, hcup]
      simp
    · have hy0 : y = 0 := by simpa [hodge, hrs] using hy
      simp [hy0]
  · have hx0 : x = 0 := by simpa [hodge, hpq] using hx
    simp [hx0]

end HodgeAtoms

module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.de_rham_class
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.tau_ceti_poincare_pairing
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_product_hodge_equivariance.hodge_invariance_of_quantum_correlators.poincare_pairing_hodge_circle_invariance.real_form_invariance.weight_orthogonality.hodge_component_pairing_orthogonality
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.Manifold
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.ProjectiveCompact
public import Mathlib.LinearAlgebra.BilinearForm.Basic

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicTopology.Singular
open scoped Manifold ContDiff TauCeti.ComplexManifold

namespace HodgeAtoms

/-- The Poincaré pairing pairs weight subspaces of opposite weights. -/
@[blueprint "ROOT.nonempty.general_nonrational.quantum_product_hodge_equivariance.hodge_invariance_of_quantum_correlators.poincare_pairing_hodge_circle_invariance.real_form_invariance.weight_orthogonality"]
theorem weight_orthogonality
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
    let W : ℤ → Submodule ℂ (DirectSum ℕ H) := fun w =>
      ⨆ p : ℤ, hodge p (p - w)
    ∀ (a b : ℤ) (x y : DirectSum ℕ H),
      a + b ≠ 0 → x ∈ W a → y ∈ W b → B x y = 0 := by
  intro X T H B hodge W a b x y hab hx hy
  have hcomponents : ∀ (p r : ℤ) (u v : DirectSum ℕ H),
      u ∈ hodge p (p - a) → v ∈ hodge r (r - b) → B u v = 0 := by
    intro p r u v hu hv
    apply hodge_component_pairing_orthogonality N Y p (p - a) r (r - b) u v hu hv
    have hdegrees : (p - (p - a)) + (r - (r - b)) = a + b := by omega
    rw [hdegrees]
    exact hab
  change x ∈ (⨆ p : ℤ, hodge p (p - a)) at hx
  change y ∈ (⨆ r : ℤ, hodge r (r - b)) at hy
  have hsum : ∀ u : DirectSum ℕ H,
      u ∈ (⨆ p : ℤ, hodge p (p - a)) →
      ∀ v : DirectSum ℕ H, v ∈ (⨆ r : ℤ, hodge r (r - b)) → B u v = 0 := by
    intro u hu
    refine Submodule.iSup_induction
      (p := fun p : ℤ => hodge p (p - a))
      (motive := fun u => ∀ v : DirectSum ℕ H,
        v ∈ (⨆ r : ℤ, hodge r (r - b)) → B u v = 0)
      hu ?_ ?_ ?_
    · intro p u hu v hv
      refine Submodule.iSup_induction
        (p := fun r : ℤ => hodge r (r - b))
        (motive := fun v => B u v = 0) hv ?_ ?_ ?_
      · intro r v hv
        exact hcomponents p r u v hu hv
      · simp [B]
      · intro v w hv hw
        calc
          B u (v + w) = B u v + B u w := (B u).map_add v w
          _ = 0 := by rw [hv, hw]; simp
    · intro v hv
      simp [B]
    · intro u v hu hv w hw
      calc
        B (u + v) w = B u w + B v w := by
          exact congrArg (fun f : DirectSum ℕ H →ₗ[ℂ] ℂ => f w) (B.map_add u v)
        _ = 0 := by rw [hu w hw, hv w hw]; simp
  exact hsum x hx y hy

end HodgeAtoms

module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.ordinary_fundamental_solution_inputs
public import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.dual_support_test
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.ordinary_cor_string_divisor
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.topological_duality.complex_chart_tau_orientation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.initial_hodge_invariance.ordinary_pullback_comp
import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.ProjectiveCompact
import Other.AlgebraicGeometry.ComplexPoint.ManifoldOrientation

public noncomputable section

open AlgebraicGeometry CategoryTheory
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes

namespace HodgeAtoms

/-- The ordinary Frobenius form detects restriction away from a compact subset
under any homeomorphism with the complex points of a smooth projective variety. -/
theorem ordinaryPairing_restrict_support
    (Y : SmoothProjectiveComplexVariety) {d : ℕ} [SmoothOfRelativeDimension d Y.over.hom]
    (B : OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ ≃ₗ[ℂ]
      Module.Dual ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (cor : effectiveNumericalCurveClasses Y.structureMap → ℕ →
      List (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ) →
      Module.Dual ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (hIn : OrdinaryFundamentalSolutionInputs Y B cor)
    {W : TopCat} (e : ComplexPoint Y.over ≃ₜ W)
    (L : Set W) (hL : IsCompact L) (x : OrdinaryCohomologyRing W ℂ)
    (hx : ∀ y : OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ,
      (∀ (Z : TopCat) (g : Z ⟶ TopCat.of (ComplexPoint Y.over)), (∀ z, e (g z) ∈ L) →
        ordinaryCohomologyPullback ℂ g.hom y = 0) →
      B (ordinaryCohomologyPullback ℂ e.toContinuousMap x) y = 0)
    {X : TopCat} (f : X ⟶ W) (hf : ∀ z, f z ∉ L) :
    ordinaryCohomologyPullback ℂ f.hom x = 0 := by
  letI : IsProjective Y.over.hom := inferInstanceAs (IsProjective Y.structureMap)
  letI : IsSeparated Y.over.hom := inferInstance
  obtain ⟨ch, o, -⟩ := complexChartTauOrientation d (ComplexPoint Y.over)
  letI := ch
  let u := ordinaryCohomologyPullback ℂ e.toContinuousMap x
  have ha : ∀ y : OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ,
      (∀ (Z : TopCat) (g : Z ⟶ TopCat.of (ComplexPoint Y.over)), (∀ z, e (g z) ∈ L) →
        ordinaryCohomologyPullback ℂ g.hom y = 0) → u * y = 0 := by
    intro y hy
    apply B.injective
    rw [map_zero]
    apply LinearMap.ext
    intro z
    rw [ordinaryPairing_mul_assoc Y B cor hIn]
    apply hx
    intro A g hg
    rw [map_mul, hy A g hg, zero_mul]
  let f' : X ⟶ TopCat.of (ComplexPoint Y.over) :=
    TopCat.ofHom (e.symm.toContinuousMap.comp f.hom)
  have h' : ∀ z, f' z ∉ e ⁻¹' L := by
    intro z
    change e (e.symm (f z)) ∉ L
    rw [e.apply_symm_apply]
    exact hf z
  have hc : IsClosed (e ⁻¹' L) := (e.isCompact_preimage.mpr hL).isClosed
  have h := ordinaryCohomologyPullback_zero_of_annihilates (2*d) o _ hc u ha f' h'
  unfold u at h
  rw [← ordinaryCohomologyPullback_comp] at h
  have he : e.toContinuousMap.comp f'.hom = f.hom := by
    apply ContinuousMap.ext
    intro z
    exact e.apply_symm_apply (f z)
  rw [he] at h
  exact h

end HodgeAtoms

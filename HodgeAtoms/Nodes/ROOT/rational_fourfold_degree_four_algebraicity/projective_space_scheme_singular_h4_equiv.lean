module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.Projective
public import TauCeti.AlgebraicTopology.Cellular.ComplexProjective.Cohomology
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.homological_degree_substack.complex_point_analytic_topology.projectivization_injective
import TauCeti.Topology.ComplexProjectiveSpace.Projectivization
import TauCeti.AlgebraicTopology.Cohomology.HomotopyInvariance
import Mathlib.Topology.Homotopy.Equiv

@[expose] public section

namespace HodgeAtoms

open AlgebraicGeometry CategoryTheory

/-- The rational singular cohomology of scheme-theoretic `ℙ⁴_ℂ` is isomorphic to that of
standard topological `ℂP⁴`. -/
@[blueprint "projective_space_scheme_singular_h4_equiv"]
theorem projectiveSpaceSchemeSingularH4Equiv :
    Nonempty
      (↥((TopCat.of (AlgebraicGeometry.ComplexPoint
          (CategoryTheory.Over.mk
            (ProjectiveSpace.toBase (Fin 5)
              (AlgebraicGeometry.Spec (CommRingCat.of ℂ)))))).singularCohomology
          (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) 4) ≃ₗ[ℚ]
        ↥((TopCat.of (TauCeti.ComplexProjectiveSpace 4)).singularCohomology
          (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) 4)) := by
  -- `φ` identifies TauCeti's `ℂP⁴` with the analytic points of scheme-theoretic `ℙ⁴_ℂ`.
  let hProj := TauCeti.ComplexProjectiveSpace.homeomorphProjectivization 4
  let ψ : TauCeti.ComplexProjectiveSpace 4 →
      ComplexPoint (Over.mk (ProjectiveSpace.toBase (Fin 5) (Spec (CommRingCat.of ℂ)))) :=
    ComplexProjectiveSpace.projectivizationToComplexPoint ∘ hProj
  have hψ_cont : Continuous ψ :=
    ComplexProjectiveSpace.continuous_projectivizationToComplexPoint.comp hProj.continuous
  have hψ_bij : Function.Bijective ψ :=
    ⟨(projectivization_injective 4).comp hProj.injective,
      ComplexProjectiveSpace.surjective_projectivizationToComplexPoint.comp hProj.surjective⟩
  let φ : TauCeti.ComplexProjectiveSpace 4 ≃ₜ
      ComplexPoint (Over.mk (ProjectiveSpace.toBase (Fin 5) (Spec (CommRingCat.of ℂ)))) :=
    hψ_cont.homeoOfEquivCompactToT2 (f := Equiv.ofBijective ψ hψ_bij)
  exact ⟨(φ.toHomotopyEquiv.singularCohomologyIso
      (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) 4).toLinearEquiv⟩

end HodgeAtoms

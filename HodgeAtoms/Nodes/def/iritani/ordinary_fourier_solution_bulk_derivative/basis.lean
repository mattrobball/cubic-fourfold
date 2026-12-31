module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.quantum
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_fails_property.total_cohomology_basis
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_fixed_decomposition.hodge_adapted_rational_basis_exists.extend_homogeneous_basis
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_operator.restricted_product.complex_betti_transport_public.complexPointULiftToBetti

public section

open AlgebraicGeometry AlgebraicTopology CategoryTheory
open scoped Classical DirectSum

namespace HodgeAtoms

/-- Ordinary complex cohomology of a smooth projective complex variety has a finite
homogeneous basis: a finite basis indexed by `Fin N` for some `N`, each basis vector
lying in a single degree `deg t`. -/
theorem bulkExistsHomogeneousBasis (Y : SmoothProjectiveComplexVariety) :
    ∃ (N : ℕ) (b : Module.Basis (Fin N) ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
      (deg : Fin N → ℕ),
      ∀ t, ∃ x : ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology
          (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) (deg t)),
        b t = DirectSum.of
          (fun r : ℕ => ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology
            (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) r)) (deg t) x := by
  obtain ⟨L, ⟨b0⟩⟩ := exists_total_cohomology_basis Y
  have := Module.Basis.finiteDimensional_of_finite b0
  have : FiniteDimensional ℂ (⨁ r : ℕ, ↥((TauCeti.singularCohomologyFunctor
      (ModuleCat.of ℂ (ULift.{0} ℂ)) ℂ (ModuleCat.of ℂ (ULift.{0} ℂ)) r).obj
        (Opposite.op (TopCat.of (ComplexPoint Y.over))))) :=
    Module.Finite.equiv (complexPointULiftToBetti Y.over).symm
  let eOrd : (⨁ r : ℕ, ↥((TauCeti.singularCohomologyFunctor
        (ModuleCat.of ℂ (ULift.{0} ℂ)) ℂ (ModuleCat.of ℂ (ULift.{0} ℂ)) r).obj
          (Opposite.op (TopCat.of (ComplexPoint Y.over))))) ≃ₗ[ℂ]
      OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ :=
    DirectSum.congrLinearEquiv fun r =>
      (actualComplexPointSingularCohomologyULiftIso Y.over ℂ r).toLinearEquiv
  have : FiniteDimensional ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ) :=
    Module.Finite.equiv eOrd
  have hb1 : (complexPointULiftToBetti Y.over).symm (b0 0) ≠ 0 :=
    fun h => (b0.linearIndependent.ne_zero 0)
      ((complexPointULiftToBetti Y.over).symm.map_eq_zero_iff.1 h)
  have hw : eOrd ((complexPointULiftToBetti Y.over).symm (b0 0)) ≠ 0 :=
    fun h => hb1 (eOrd.map_eq_zero_iff.1 h)
  obtain ⟨n₀, hn₀⟩ : ∃ n, (eOrd ((complexPointULiftToBetti Y.over).symm (b0 0))) n ≠ 0 := by
    by_contra h
    push Not at h
    exact hw (DFinsupp.ext fun n => by simpa using h n)
  set a := (eOrd ((complexPointULiftToBetti Y.over).symm (b0 0))) n₀ with ha_def
  have hof : DirectSum.of (fun n : ℕ => ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology
      (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) n)) n₀ a ≠ 0 := by
    intro h
    apply hn₀
    have h2 := congrArg (fun u : DirectSum ℕ (fun n : ℕ =>
      ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology
        (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) n)) => u n₀) h
    simpa [DirectSum.of_eq_same] using h2
  have hv_li : LinearIndependent ℂ
      (fun _ : Fin 1 => DirectSum.of (fun n : ℕ =>
        ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology
          (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) n)) n₀ a) :=
    linearIndependent_unique_iff.mpr hof
  obtain ⟨L', -, b, e, hb, -, -⟩ := exists_homogeneousBasis_extending (K := ℂ)
    (V := fun n : ℕ => ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology
      (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) n))
    0 (fun _ => DirectSum.of _ n₀ a) (fun _ => n₀) (fun _ => ⟨a, rfl⟩) hv_li
  exact ⟨L' + 1, b, e, hb⟩

end HodgeAtoms

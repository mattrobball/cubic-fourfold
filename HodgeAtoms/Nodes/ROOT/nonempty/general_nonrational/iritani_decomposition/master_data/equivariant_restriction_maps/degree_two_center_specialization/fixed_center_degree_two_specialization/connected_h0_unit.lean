module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Analysis.Complex.Basic
public import TauCeti.AlgebraicTopology.Cohomology.Basic
import TauCeti.AlgebraicTopology.Cohomology.DegreeZero

@[expose] public noncomputable section

open CategoryTheory

namespace HodgeAtoms

/-- On a path-connected space, the constant degree-zero singular cocycle induces the canonical
unit-coordinate equivalence from the complex numbers to Tau Ceti singular cohomology. -/
@[blueprint "ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.degree_two_center_specialization.fixed_center_degree_two_specialization.connected_h0_unit"]
theorem connectedSingularH0UnitEquiv (Z : TopCat) [PathConnectedSpace Z] :
    ∃ e : ℂ ≃ₗ[ℂ]
      (TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) 0).obj
        (Opposite.op Z),
      ∀ c : ℂ, e c = c •
        ((Z.singularCochainComplex (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ)).homologyπ 0
          (Z.constSingularCocycle ℂ (𝟙 (ModuleCat.of ℂ ℂ)))) := by
  obtain ⟨x₀⟩ : Nonempty Z := inferInstance
  refine ⟨(TauCeti.singularCohomologyZeroEvalEquiv (k := ℂ) x₀).symm, fun c ↦ ?_⟩
  have h1 : (TauCeti.singularCohomologyZeroEvalEquiv (k := ℂ) x₀).symm c =
      c • Z.singularCohomologyZeroOne (k := ℂ) :=
    TauCeti.singularCohomologyZeroEvalEquiv_symm_apply x₀ c
  have h2 : Z.singularCohomologyZeroOne (k := ℂ) =
      (Z.singularCochainComplex (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ)).homologyπ 0
        (Z.constSingularCocycle ℂ (𝟙 (ModuleCat.of ℂ ℂ))) :=
    TopCat.singularCohomologyZeroOne_def (k := ℂ) Z
  have h2' : c • Z.singularCohomologyZeroOne (k := ℂ) =
      c • ((Z.singularCochainComplex (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ)).homologyπ 0
        (Z.constSingularCocycle ℂ (𝟙 (ModuleCat.of ℂ ℂ)))) :=
    congrArg _ h2
  exact h1.trans h2'

end HodgeAtoms

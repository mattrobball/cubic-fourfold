module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_normal_chern_factors
public import HodgeAtoms.Nodes.«def».iritani.master_normal_chern_factors.api

public section

open MvPolynomial

namespace HodgeAtoms

/-- The equivariant parameter `λ` is a unit in the localized Borel loop cohomology of any
`ℂˣ`-space `F`: it is the image of the nonzero homogeneous polynomial `X true` of degree one
of `ℂ[λ, z]`, and every such polynomial becomes a unit in the homogeneous localization. -/
theorem isUnit_localizedLambda (F : Type) [TopologicalSpace F] [MulAction ℂˣ F]
    [ContinuousSMul ℂˣ F] :
    IsUnit (localizedLambda F) := by
  have hp_mem : (MvPolynomial.X true : MvPolynomial Bool ℂ) ∈
      Submonoid.closure {q : MvPolynomial Bool ℂ | q ≠ 0 ∧ ∃ n : ℕ, q.IsHomogeneous n} :=
    Submonoid.subset_closure ⟨MvPolynomial.X_ne_zero true, 1,
      MvPolynomial.isHomogeneous_X ℂ true⟩
  have hp_unit :
      IsUnit (algebraMap (MvPolynomial Bool ℂ) (HomogeneousParameterLocalization ℂ)
        (MvPolynomial.X true)) :=
    IsLocalization.map_units (HomogeneousParameterLocalization ℂ) ⟨_, hp_mem⟩
  have h := IsUnit.map
    (algebraMap (HomogeneousParameterLocalization ℂ) (LocalizedBorelLoopCohomology F ℂ)) hp_unit
  rw [← IsScalarTower.algebraMap_apply (MvPolynomial Bool ℂ) (HomogeneousParameterLocalization ℂ)
      (LocalizedBorelLoopCohomology F ℂ), ← localizedLambda_def F] at h
  exact h

end HodgeAtoms

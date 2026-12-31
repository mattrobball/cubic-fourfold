module

public import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.low_degree_hodge_dimensions.structure_sheaf_cohomology.hypersurface_structure_sequence.hypersurface_exact_sequence.associated_sheaf_exact.chart_tilde_identification.graded_module_induced_sheaf_morphismChild4
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import TauCeti.LinearAlgebra.Graded.Shift

public meta import HodgeAtoms.Blueprint.Attr

@[expose] public section

noncomputable section

open CategoryTheory Opposite TopologicalSpace AlgebraicGeometry TopCat
open AlgebraicGeometry.ProjectiveSpectrum (Proj.structureSheaf)

namespace HodgeAtoms

local notation "R" => MvPolynomial (Fin 6) ℂ
local notation "𝒜" => MvPolynomial.homogeneousSubmodule (Fin 6) ℂ
local notation "𝒜ℤ" => MvPolynomial.weightedHomogeneousSubmodule ℂ (1 : Fin 6 → ℤ)

attribute [local instance] MvPolynomial.gradedAlgebra MvPolynomial.weightedGradedAlgebra

set_option backward.isDefEq.respectTransparency false in
/-- The functorial morphism of associated module sheaves induced by a degree-zero graded
`R`-linear map. It is the unique sheaf morphism whose value at every point of every open is the
localized map induced by `ψ`; on `D₊(g)` this sends `m / g^k` to `ψ(m) / g^k`. -/
@[blueprint "ROOT.low_degree_hodge_classes.low_degree_hodge_dimensions.structure_sheaf_cohomology.hypersurface_structure_sequence.hypersurface_exact_sequence.associated_sheaf_exact.chart_tilde_identification.graded_module_induced_sheaf_morphism"]
def gradedModuleInducedSheafMorphism
    {M N : Type}
    [AddCommGroup M] [Module R M] [Module ℂ M] [IsScalarTower ℂ R M]
    [AddCommGroup N] [Module R N] [Module ℂ N] [IsScalarTower ℂ R N]
    (𝓜 : ℤ → Submodule ℂ M) [DirectSum.Decomposition 𝓜]
    [SetLike.GradedSMul 𝒜ℤ 𝓜]
    (𝓝 : ℤ → Submodule ℂ N) [DirectSum.Decomposition 𝓝]
    [SetLike.GradedSMul 𝒜ℤ 𝓝]
    (ψ : M →ₗ[R] N)
    (hψ : LinearMap.IsHomogeneous ψ 𝓜 𝓝 0) :
    (associatedGradedModuleSheafOnProj 𝓜) ⟶
      (associatedGradedModuleSheafOnProj 𝓝) := by
  exact ⟨gradedModuleInducedSheafMorphismAsPresheafHom 𝓜 𝓝 ψ hψ⟩

end HodgeAtoms

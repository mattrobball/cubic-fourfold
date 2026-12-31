module

public import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.low_degree_hodge_dimensions.coherent_dolbeault_comparison.projective_coherent_resolution.exact_sheafification.finite_sum_of_shifts_to_twists.Child1

public meta import HodgeAtoms.Blueprint.Attr

@[expose] public noncomputable section

namespace HodgeAtoms

local notation "R" => MvPolynomial (Fin 6) ℂ
local notation "𝒜" => MvPolynomial.homogeneousSubmodule (Fin 6) ℂ
local notation "𝒜ℤ" => MvPolynomial.weightedHomogeneousSubmodule ℂ (1 : Fin 6 → ℤ)

attribute [local instance] MvPolynomial.gradedAlgebra MvPolynomial.weightedGradedAlgebra

/-- The canonical shift-to-twist morphism: for each integer `k`, the morphism whose value on every
open and section is the pointwise map from the homogeneous localization to the ordinary
localization defining the local-fraction twisting sheaf. -/
@[blueprint "ROOT.low_degree_hodge_classes.low_degree_hodge_dimensions.coherent_dolbeault_comparison.projective_coherent_resolution.exact_sheafification.finite_sum_of_shifts_to_twists.Child2"]
noncomputable def shiftToTwist (k : ℤ) :
    associatedGradedModuleSheafFunctor.obj
        ((TauCeti.GradedModuleCat.shiftFunctor (-k)).obj
          (@TauCeti.GradedModuleCat.regular _ _ _ _ _ 𝒜ℤ _ _)) ⟶
      AlgebraicGeometry.Proj.twistingSheaf 𝒜 k :=
  Classical.choose (shiftToTwist_exists k)


end HodgeAtoms

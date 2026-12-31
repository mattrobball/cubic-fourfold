module

public import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.low_degree_hodge_dimensions.coherent_dolbeault_comparison.projective_coherent_resolution.exact_sheafification.associated_graded_module_sheaf_functor.c1
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.low_degree_hodge_dimensions.coherent_dolbeault_comparison.projective_coherent_resolution.exact_sheafification.associated_graded_module_sheaf_functor.c2

public meta import HodgeAtoms.Blueprint.Attr

@[expose] public noncomputable section

open CategoryTheory Opposite TopologicalSpace AlgebraicGeometry

namespace HodgeAtoms

local notation "R" => MvPolynomial (Fin 6) ℂ
local notation "𝒜" => MvPolynomial.homogeneousSubmodule (Fin 6) ℂ
local notation "𝒜ℤ" => MvPolynomial.weightedHomogeneousSubmodule ℂ (1 : Fin 6 → ℤ)

attribute [local instance] MvPolynomial.gradedAlgebra MvPolynomial.weightedGradedAlgebra

/-- The associated-sheaf functor on internally graded modules over the weighted homogeneous
coordinate ring. It sends a graded module to its associated module sheaf on `Proj`, and a
degree-zero graded linear map to the induced sheaf morphism. -/
@[blueprint "ROOT.low_degree_hodge_classes.low_degree_hodge_dimensions.coherent_dolbeault_comparison.projective_coherent_resolution.exact_sheafification.associated_graded_module_sheaf_functor"]
noncomputable def associatedGradedModuleSheafFunctor :
    TauCeti.GradedModuleCat.{0} 𝒜ℤ ⥤ (Proj 𝒜).Modules where
  obj M := associatedGradedModuleSheafOnProj M.grading.piece
  map {M N} f :=
    gradedModuleInducedSheafMorphism M.grading.piece N.grading.piece f.hom
      f.isHomogeneous
  map_id := associatedGradedModuleSheafFunctor_map_id_and_pointwise.1
  map_comp := private associatedGradedModuleSheafFunctor_map_comp

end HodgeAtoms

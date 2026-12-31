module

public import TauCeti.Algebra.Category.GradedModuleCat.Coproducts.Basic
public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Basic.Complex.Basic
public import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace HodgeAtoms

local notation "R" => MvPolynomial (Fin 6) ℂ
local notation "Aℤ" => MvPolynomial.weightedHomogeneousSubmodule ℂ (1 : Fin 6 → ℤ)

@[blueprint "ROOT.low_degree_hodge_classes.low_degree_hodge_dimensions.coherent_dolbeault_comparison.projective_coherent_resolution.exact_sheafification.graded_module_category"]
theorem gradedModuleCategoryStructure :
    HasFiniteBiproducts (TauCeti.GradedModuleCat.{0} Aℤ) ∧
      Nonempty
        (TauCeti.GradedModuleCat.{0} Aℤ ⥤ ModuleCat.{0} R) := by
  exact ⟨CategoryTheory.Abelian.hasFiniteBiproducts, ⟨TauCeti.GradedModuleCat.toModuleCat⟩⟩

end HodgeAtoms

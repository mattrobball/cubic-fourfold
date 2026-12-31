module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».concept.poincare_dual.child2
public import HodgeAtoms.Nodes.«def».iritani.borel_trivial_action_localized_equiv
public import HodgeAtoms.Nodes.«def».iritani.homogeneous_parameter_translation
public import TauCeti.AlgebraicTopology.Cohomology.Kronecker
public import Mathlib.LinearAlgebra.TensorProduct.Tower

public noncomputable section

open AlgebraicTopology.Singular CategoryTheory
open scoped TensorProduct

namespace HodgeAtoms

local notation "A" => HomogeneousParameterLocalization ℂ

/-- Integration on a compact oriented fixed component in the trivial-action
Künneth presentation. The ordinary integration is evaluation of the
top-degree part on the rational fundamental class and the character factor
is retained unchanged. -/
@[blueprint "localized_fixed_borel_integral"]
def localizedFixedBorelIntegral (F : Type) [TopologicalSpace F] [T2Space F]
    (b : ℕ) [ChartedSpace (Fin b → ℝ) F] [CompactSpace F]
    (o : TauCeti.HomologicalOrientation F (Fin b → ℝ) b) :
    (A ⊗[ℚ] OrdinaryCohomologyRing F ℚ) →ₗ[A] A := by
  let fund := coefficientFundamentalClass ℚ b F o
  let evaluate : (Homology ℚ (TopCat.of F) b ⟶ ModuleCat.of ℚ ℚ) →ₗ[ℚ] ℚ :=
    { toFun := fun f => f.hom fund
      map_add' := by intro f g; rfl
      map_smul' := by intro a f; rfl }
  let trace := evaluate.comp ((TopCat.of F).singularKronecker
    (R := ModuleCat.of ℚ ℚ) (M := ModuleCat.of ℚ ℚ) ℚ b)
  let gradedTrace := trace.comp
    (DirectSum.component ℚ ℕ (fun j =>
      ((TopCat.of F).singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) j : Type)) b)
  exact (TensorProduct.AlgebraTensorModule.rid ℚ A A).toLinearMap.comp (gradedTrace.baseChange A)

end HodgeAtoms

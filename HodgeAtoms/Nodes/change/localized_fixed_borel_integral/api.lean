module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.localized_fixed_borel_integral
import all HodgeAtoms.Nodes.change.localized_fixed_borel_integral

public section

open AlgebraicTopology.Singular CategoryTheory
open scoped TensorProduct

namespace HodgeAtoms

local notation "A" => HomogeneousParameterLocalization ℂ

variable (F : Type) [TopologicalSpace F] [T2Space F]
  (b : ℕ) [ChartedSpace (Fin b → ℝ) F] [CompactSpace F]
  (o : TauCeti.HomologicalOrientation F (Fin b → ℝ) b)

/-- Evaluation of `localizedFixedBorelIntegral` on a pure tensor in the trivial-action
Künneth presentation. The ordinary integration is evaluated on the rational fundamental
class via the singular Kronecker pairing and the character factor is retained unchanged. -/
theorem localizedFixedBorelIntegral_tmul
    (a : A) (x : OrdinaryCohomologyRing F ℚ) :
    localizedFixedBorelIntegral F b o (a ⊗ₜ[ℚ] x) =
      a * algebraMap ℚ A (((TopCat.of F).singularKronecker (R := ModuleCat.of ℚ ℚ)
        (M := ModuleCat.of ℚ ℚ) ℚ b (x b)).hom (coefficientFundamentalClass ℚ b F o)) := by
  show (TensorProduct.AlgebraTensorModule.rid ℚ A A).toLinearMap
      ((LinearMap.baseChange A
        (LinearMap.comp
          (LinearMap.comp
            ({ toFun := fun f => f.hom (coefficientFundamentalClass ℚ b F o),
               map_add' := fun _ _ => rfl,
               map_smul' := fun _ _ => rfl } :
             (Homology ℚ (TopCat.of F) b ⟶ ModuleCat.of ℚ ℚ) →ₗ[ℚ] ℚ)
            ((TopCat.of F).singularKronecker (R := ModuleCat.of ℚ ℚ) (M := ModuleCat.of ℚ ℚ) ℚ b))
          (DirectSum.component ℚ ℕ (fun j =>
            ((TopCat.of F).singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) j : Type)) b)))
        (a ⊗ₜ[ℚ] x)) = _
  rw [LinearMap.baseChange_tmul]
  change (TensorProduct.AlgebraTensorModule.rid ℚ A A).toLinearMap
      (a ⊗ₜ[ℚ] ((TopCat.of F).singularKronecker (R := ModuleCat.of ℚ ℚ) (M := ModuleCat.of ℚ ℚ) ℚ b
        (x b)).hom (coefficientFundamentalClass ℚ b F o)) = _
  rw [LinearEquiv.coe_toLinearMap, TensorProduct.AlgebraTensorModule.rid_tmul, Algebra.smul_def,
    mul_comm]

end HodgeAtoms

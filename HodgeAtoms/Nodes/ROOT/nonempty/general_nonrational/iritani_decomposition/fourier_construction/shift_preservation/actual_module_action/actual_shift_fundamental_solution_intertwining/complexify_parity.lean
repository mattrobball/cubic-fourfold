module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.complexify_fixed_borel_coefficients
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.localized_pairing_ops
import HodgeAtoms.Nodes.«def».iritani.borel_trivial_action_localized_equiv_public.trivialActionLocalizedHom.api
import Mathlib.Algebra.DirectSum.Basic
import Mathlib.Algebra.DirectSum.Module
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Algebra.Module.LinearMap.Rat
import Mathlib.Algebra.Module.NatInt
import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.LinearAlgebra.TensorProduct.Tower

public noncomputable section

open AlgebraicTopology.Singular CategoryTheory
open scoped TensorProduct

namespace HodgeAtoms

local notation "A" => HomogeneousParameterLocalization ℂ

set_option linter.style.haveILetI false

/-- For a trivial continuous `ℂˣ`-action on `F`, complexifying the rational degree-parity
sign class gives the same result as applying the localized Borel loop parity to the
complexified class. -/
theorem complexifyFixedBorelCoefficients_parity
    (F : Type) [TopologicalSpace F] [MulAction ℂˣ F] [ContinuousSMul ℂˣ F]
    (htriv : ∀ (t : ℂˣ) (x : F), t • x = x)
    (x : A ⊗[ℚ] OrdinaryCohomologyRing F ℚ) :
    complexifyFixedBorelCoefficients F htriv
      (LinearMap.baseChange A (DirectSum.lmap (R := ℚ)
        (fun q : ℕ => ((-1 : ℚ) ^ q) • LinearMap.id (R := ℚ)
          (M := ((TopCat.of F).singularCohomology
            (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) q : Type)))) x) =
      localizedBorelLoopParity F (complexifyFixedBorelCoefficients F htriv x) := by
  classical
  letI : Module ℚ (OrdinaryCohomologyRing F ℂ) :=
    Module.compHom _ (algebraMap ℚ ℂ)
  induction x using TensorProduct.inductionOn with
  | add x₁ x₂ hx₁ hx₂ => simp [map_add, hx₁, hx₂]
  | tmul s y =>
    induction y using DirectSum.induction_on with
    | zero => simp
    | add y₁ y₂ hy₁ hy₂ =>
      rw [TensorProduct.tmul_add]
      simp only [map_add]
      rw [hy₁, hy₂]
    | of q u =>
      have hpowQ : ((((-1 : ℤ) ^ q : ℤ) : ℚ)) = (-1 : ℚ) ^ q := by
        simp only [Int.cast_pow, Int.cast_neg, Int.cast_one]
      have hpowC : ((((-1 : ℤ) ^ q : ℤ) : ℂ)) = (-1 : ℂ) ^ q := by
        simp only [Int.cast_pow, Int.cast_neg, Int.cast_one]
      have hrc : rationalToComplexCohomology (TopCat.of F) q ((-1 : ℚ) ^ q • u)
          = (-1 : ℂ) ^ q • rationalToComplexCohomology (TopCat.of F) q u := by
        rw [← hpowQ, Int.cast_smul_eq_zsmul, map_zsmul, ← hpowC, Int.cast_smul_eq_zsmul]
      conv_lhs =>
        rw [complexifyFixedBorelCoefficients_def F htriv]
        simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply]
        rw [LinearMap.baseChange_tmul, DirectSum.lmap_of]
        simp only [LinearMap.smul_apply, LinearMap.id_apply]
        rw [LinearMap.baseChange_tmul, AddMonoidHom.coe_toRatLinearMap, DirectSum.map_of,
          TensorProduct.mapOfCompatibleSMul_tmul]
        rw [(trivialActionLocalizedHom_spec F htriv).1]
        rw [hrc, DirectSum.of_smul]
      conv_rhs =>
        rw [complexifyFixedBorelCoefficients_def F htriv]
        simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply]
        rw [LinearMap.baseChange_tmul, AddMonoidHom.coe_toRatLinearMap, DirectSum.map_of,
          TensorProduct.mapOfCompatibleSMul_tmul]
        rw [localizedBorelLoopParity_trivialAction (Y := F) htriv]
        rw [ordinaryCohomologyParity_of F q (rationalToComplexCohomology (TopCat.of F) q u)]
        rw [(trivialActionLocalizedHom_spec F htriv).1]

end HodgeAtoms

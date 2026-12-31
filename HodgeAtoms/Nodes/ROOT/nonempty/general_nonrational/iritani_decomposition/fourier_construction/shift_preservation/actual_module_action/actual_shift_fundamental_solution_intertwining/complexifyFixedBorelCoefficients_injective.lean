module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.complexify_fixed_borel_coefficients
public import Mathlib.RingTheory.TensorProduct.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Tower
import TauCeti.Algebra.Category.ModuleCat.Injective.Semisimple
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.complexify_mul
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.LinearAlgebra.TensorProduct.Lift
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.incidence_correlator_count.chern_pairing_to_chow_degree.coeff_change
import HodgeAtoms.Nodes.«def».iritani.borel_trivial_action_localized_equiv_public.trivialActionLocalizedHom.api

public section

open CategoryTheory AlgebraicTopology.Singular
open scoped TensorProduct

namespace HodgeAtoms

local notation "A" => HomogeneousParameterLocalization ℂ

/-- Testing against rational homology detects each coefficient of a tensor in a
rational basis of the localization, including on open subsets of a fixed component. -/
theorem complexifyFixedBorelCoefficients_injective
    (F : Type) [TopologicalSpace F] [MulAction ℂˣ F] [ContinuousSMul ℂˣ F]
    (htriv : ∀ (t : ℂˣ) (x : F), t • x = x) :
    Function.Injective (complexifyFixedBorelCoefficients F htriv) := by
  classical
  let T := TopCat.of F
  let b := Module.Free.chooseBasis ℚ A
  let D := DirectSum.map (rationalToComplexCohomology T)
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  obtain ⟨c, rfl⟩ := TensorProduct.eq_repr_basis_left b x
  have hz : ∑ i ∈ c.support, b i ⊗ₜ[ℂ] D (c i) = 0 := by
    apply (trivialActionLocalizedHom_bijective F htriv).1
    rw [map_sum, map_zero]
    simp only [Finsupp.sum, map_sum, complexifyFixedBorelCoefficients_tmul] at hx
    exact hx
  have hc (i) (hi : i ∈ c.support) : c i = 0 := by
    apply DFinsupp.ext
    intro n
    let kr := T.singularKronecker (R := ModuleCat.of ℚ ℚ) (M := ModuleCat.of ℚ ℚ) ℚ n
    let _ : CategoryTheory.Injective (ModuleCat.of ℚ ℚ) := ModuleCat.injective_of_isSemisimpleRing ℚ _
    apply (T.singularKronecker_bijective (R := ModuleCat.of ℚ ℚ) (M := ModuleCat.of ℚ ℚ) ℚ n).1
    rw [DirectSum.zero_apply, map_zero]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro z
    let ev : OrdinaryCohomologyRing F ℂ →ₗ[ℂ] A :=
      { toFun := fun u => algebraMap ℂ A (mixedKroneckerPairing ℂ T n (u n) z)
        map_add' := by
          intro u v
          simp only [DirectSum.add_apply, map_add, LinearMap.add_apply]
        map_smul' := by
          intro r u
          simp only [DirectSum.smul_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
            map_mul, RingHom.id_apply]
          rw [Algebra.smul_def] }
    let g := fun j => (kr ((c j) n)).hom z
    have he : ∑ j ∈ c.support, g j • b j = 0 := by
      have h := congrArg (ev.liftBaseChange A) hz
      rw [map_sum, map_zero] at h
      refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_) h
      rw [LinearMap.liftBaseChange_tmul, smul_eq_mul]
      change g j • b j = b j * algebraMap ℂ A (mixedKroneckerPairing ℂ T n (D (c j) n) z)
      rw [show D (c j) n = rationalToComplexCohomology T n ((c j) n) from rfl,
        ChernPairing.changeQC_mixedKronecker, ← IsScalarTower.algebraMap_apply ℚ ℂ A,
        Algebra.smul_def, mul_comm]
    exact linearIndependent_iff'.mp b.linearIndependent c.support g he i hi
  exact Finset.sum_eq_zero fun i hi => by simp only [hc i hi, TensorProduct.tmul_zero]

end HodgeAtoms

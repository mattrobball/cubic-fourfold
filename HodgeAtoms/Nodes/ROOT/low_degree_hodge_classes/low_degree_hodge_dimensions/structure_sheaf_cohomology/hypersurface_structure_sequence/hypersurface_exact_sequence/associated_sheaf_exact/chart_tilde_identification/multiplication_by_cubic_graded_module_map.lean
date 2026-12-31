module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import TauCeti.LinearAlgebra.Graded.Shift
public import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.low_degree_hodge_dimensions.structure_sheaf_cohomology.hypersurface_structure_sequence.hypersurface_exact_sequence.associated_sheaf_exact.chart_tilde_identification.r_minus_three_graded_module

@[expose] public section

namespace HodgeAtoms

noncomputable section

/-- Multiplication by a homogeneous cubic, with its native polynomial-ring-linear map and
its degree-preservation proof for the already defined `R(-3)` grading. -/
@[blueprint "ROOT.low_degree_hodge_classes.low_degree_hodge_dimensions.structure_sheaf_cohomology.hypersurface_structure_sequence.hypersurface_exact_sequence.associated_sheaf_exact.chart_tilde_identification.multiplication_by_cubic_graded_module_map"]
def multiplicationByCubicGradedModuleMap
    (F : MvPolynomial (Fin 6) ℂ)
    (hF : F ∈ MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 3) :
    { f : MvPolynomial (Fin 6) ℂ →ₗ[MvPolynomial (Fin 6) ℂ]
        MvPolynomial (Fin 6) ℂ //
      LinearMap.IsHomogeneous f rMinusThreeGradedModule
        (fun n : ℤ =>
          if 0 ≤ n then MvPolynomial.homogeneousSubmodule (Fin 6) ℂ n.toNat else ⊥) 0 } := by
  refine ⟨LinearMap.mulLeft (MvPolynomial (Fin 6) ℂ) F, ?_⟩
  change LinearMap.IsHomogeneous
    (LinearMap.mulLeft (MvPolynomial (Fin 6) ℂ) F)
    (TauCeti.Graded.shift
      (fun d : ℤ =>
        if 0 ≤ d then MvPolynomial.homogeneousSubmodule (Fin 6) ℂ d.toNat else ⊥)
      (-3))
    (fun n : ℤ =>
      if 0 ≤ n then MvPolynomial.homogeneousSubmodule (Fin 6) ℂ n.toNat else ⊥) 0
  rw [LinearMap.isHomogeneous_shift_source_iff]
  simp only [sub_neg_eq_add, zero_add]
  rw [LinearMap.isHomogeneous_def]
  intro n x hx
  by_cases hn : 0 ≤ n
  · have hx' : x ∈ MvPolynomial.homogeneousSubmodule (Fin 6) ℂ n.toNat := by
      simpa [hn] using hx
    have hmul : F * x ∈ MvPolynomial.homogeneousSubmodule (Fin 6) ℂ (3 + n.toNat) :=
      MvPolynomial.homogeneousSubmodule_mul 3 n.toNat
        (Submodule.mul_mem_mul hF hx')
    have hdegree : (n + 3).toNat = n.toNat + 3 := by omega
    have hnp : 0 ≤ n + 3 := by omega
    simpa only [ite_eq_left hnp, LinearMap.mulLeft_apply, hdegree, Nat.add_comm] using hmul
  · have hx0 : x = 0 := by
      have hxbot : x ∈ (⊥ : Submodule ℂ (MvPolynomial (Fin 6) ℂ)) := by
        simpa [hn] using hx
      simpa using hxbot
    simp [LinearMap.mulLeft_apply, hx0]

end

end HodgeAtoms

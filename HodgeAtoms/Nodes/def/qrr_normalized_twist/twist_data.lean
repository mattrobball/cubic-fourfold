module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Polynomial.Eval.Coeff
public import Mathlib.RingTheory.Nilpotent.Exp
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.cycle_class_hodge.component_class_hodge.hodge_type_of_pairing_orthogonality
import Mathlib.Algebra.Polynomial.Div
import TauCeti.RingTheory.GradedAlgebra.DirectSum
public import HodgeAtoms.Nodes.«def».qrr_normalized_twist.twist_data_public.energy
import HodgeAtoms.Nodes.«def».qrr_normalized_twist.twist_data_public.energy.api
import TauCeti.RingTheory.GradedAlgebra.FiniteType

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicTopology TauCeti.AlgebraicGeometry
open scoped DirectSum TensorProduct

namespace HodgeAtoms.QRR

open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
  (effectiveNumericalCurveClasses energyOnEffectiveNumericalClasses)

variable (F : SmoothProjectiveComplexVariety)





theorem cohomology_eq_zero (n : ℕ) (hn : 2 * TopologicalSpace.dim F.over.left < n)
    (a : CohomologyRing F) (ha : a ∈ DirectSum.summand ℂ (cohomologyPart F) n) : a = 0 := by
  obtain ⟨h1, h2⟩ := gradedPoincarePairing_nondeg_and_deg F (TopologicalSpace.dim F.over.left)
  rw [DirectSum.summand_def] at ha
  obtain ⟨a, rfl⟩ := ha
  refine h1 _ fun y => ?_
  induction y using DirectSum.induction_on with
  | zero => exact map_zero _
  | add y y' hy hy' => exact (map_add _ _ _).trans (by rw [hy, hy', add_zero])
  | of m y => exact h2 n m a y (by omega)


theorem twistExponent_pow_coeff_mem {W : Finset ℤ} (V : W → FiniteLocallyFreeSheaf F.scheme)
    (m j : ℕ) :
    ((twistExponent F V) ^ m).coeff j ∈ DirectSum.summand ℂ (cohomologyPart F) (2 * j) := by
  induction m generalizing j with
  | zero =>
    rw [pow_zero, Polynomial.coeff_one]
    split_ifs with h
    · subst h
      exact SetLike.GradedOne.one_mem (A := DirectSum.summand ℂ (cohomologyPart F))
    · exact Submodule.zero_mem _
  | succ m ih =>
    rw [pow_succ, Polynomial.coeff_mul]
    refine Submodule.sum_mem _ fun ab hab => ?_
    have h := SetLike.mul_mem_graded (A := DirectSum.summand ℂ (cohomologyPart F)) (ih ab.1)
      (twistExponent_coeff_mem F V ab.2)
    rwa [← Nat.mul_add, Finset.HasAntidiagonal.mem_antidiagonal.mp hab] at h







end HodgeAtoms.QRR

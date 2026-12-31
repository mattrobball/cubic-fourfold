module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Polynomial.Eval.Coeff
public import Mathlib.RingTheory.Nilpotent.Exp
import Mathlib.Algebra.Polynomial.Div
import TauCeti.RingTheory.GradedAlgebra.DirectSum
public import HodgeAtoms.Nodes.«def».qrr_normalized_twist.twist_data_public.energy
import Mathlib.Algebra.Lie.Basic
import Mathlib.Analysis.InnerProductSpace.Positive
import all HodgeAtoms.Nodes.«def».qrr_normalized_twist.twist_data_public.energy

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicTopology TauCeti.AlgebraicGeometry
open scoped DirectSum TensorProduct

namespace HodgeAtoms.QRR

open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
  (effectiveNumericalCurveClasses energyOnEffectiveNumericalClasses)

variable (F : SmoothProjectiveComplexVariety)






theorem twistExponent_coeff_mem {W : Finset ℤ} (V : W → FiniteLocallyFreeSheaf F.scheme) (j : ℕ) :
    (twistExponent F V).coeff j ∈ DirectSum.summand ℂ (cohomologyPart F) (2 * j) := by
  rw [twistExponent, Polynomial.finsetSum_coeff]
  refine Submodule.sum_mem _ fun k _ => ?_
  rw [Polynomial.coeff_monomial, Finsupp.single_apply]
  split_ifs with h
  · subst h
    refine Submodule.sum_mem _ fun α _ => ?_
    split_ifs with _hα
    · exact Submodule.zero_mem _
    · exact Submodule.smul_mem _ _ (bundleChernCharacter_mem F (V α) k)
  · exact Submodule.zero_mem _








end HodgeAtoms.QRR

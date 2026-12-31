module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Polynomial.Eval.Coeff
public import Mathlib.RingTheory.Nilpotent.Exp
import Mathlib.Algebra.Polynomial.Div
import TauCeti.RingTheory.GradedAlgebra.DirectSum
import HodgeAtoms.Nodes.«def».qrr_normalized_twist.twist_data
public import HodgeAtoms.Nodes.«def».qrr_normalized_twist.twist_data_public.energy
import Mathlib.Algebra.Lie.Basic
import Mathlib.Analysis.InnerProductSpace.Positive
import TauCeti.Data.Nat.Factorial.Basic
import TauCeti.Topology.Sets.Opens
import all HodgeAtoms.Nodes.«def».qrr_normalized_twist.twist_data_public.energy

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicTopology TauCeti.AlgebraicGeometry
open scoped DirectSum TensorProduct

namespace HodgeAtoms.QRR

open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
  (effectiveNumericalCurveClasses energyOnEffectiveNumericalClasses)

variable (F : SmoothProjectiveComplexVariety)








theorem twistExponent_pow_eq_zero {W : Finset ℤ} (V : W → FiniteLocallyFreeSheaf F.scheme) :
    (twistExponent F V) ^ (TopologicalSpace.dim F.over.left + 1) = 0 := by
  have h0 : (twistExponent F V).coeff 0 = 0 := by
    rw [twistExponent, Polynomial.finsetSum_coeff]
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [Polynomial.coeff_monomial, Finsupp.single_apply]
    split_ifs with h
    · subst h
      simp [twistParameter]
    · rfl
  have h1 : Polynomial.X ^ (TopologicalSpace.dim F.over.left + 1) ∣
      (twistExponent F V) ^ (TopologicalSpace.dim F.over.left + 1) := by
    obtain ⟨q, hq⟩ := Polynomial.X_dvd_iff.mpr h0
    refine ⟨q ^ (TopologicalSpace.dim F.over.left + 1), ?_⟩
    rw [hq, (Polynomial.commute_X q).mul_pow]
  refine AddMonoidAlgebra.ext (Finsupp.ext fun j => ?_)
  rw [Polynomial.coeff_zero]
  rcases Nat.lt_or_ge j (TopologicalSpace.dim F.over.left + 1) with h | h
  · exact Polynomial.X_pow_dvd_iff.mp h1 j h
  · exact cohomology_eq_zero F (2 * j) (by omega) _ (twistExponent_pow_coeff_mem F V _ j)






end HodgeAtoms.QRR

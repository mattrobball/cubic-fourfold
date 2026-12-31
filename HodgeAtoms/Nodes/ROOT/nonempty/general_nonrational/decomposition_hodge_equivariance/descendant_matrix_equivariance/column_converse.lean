module

public import HodgeAtoms.Nodes.«def».iritani.loop_bulk_substitution
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Finsupp.Weight
public import Mathlib.Data.Finset.Sort
public import Mathlib.Algebra.Order.Antidiag.Finsupp
public import Mathlib.LinearAlgebra.Basis.Defs
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.bulk_series_linear_subst.linear_subst_coeff
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.descendant_matrix_equivariance.odd_degree
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.birkhoff_equivariance.loop_coefficients

public section
namespace HodgeAtoms
open TauCeti

/-- A signed column identity implies actual loop substitution entrywise.
Only scalar substitution is needed at each loop power. -/
theorem loopBulkSubstitution_of_descendantColumn_linear_coeff
    {K D J V : Type} [Fintype K] [LinearOrder K] [AddCommMonoid D]
    [Fintype J] [AddCommGroup V] [Module ℂ V]
    (p : K → ZMod 2) (e : D →+ ℝ)
    (U : Matrix K K ℂ) (hU : ∀ i j, U i j ≠ 0 → p i = p j)
    (b : Module.Basis J ℂ V) (δ : J → ℕ)
    (M M' : J → TauCeti.NovikovSeries (TauCeti.SuperMvPowerSeries p
      (AlgHom.id (LaurentSeries (LaurentPolynomial ℂ)) (LaurentSeries (LaurentPolynomial ℂ)))) D e) :
    let lin : K → TauCeti.NovikovSeries (TauCeti.SuperMvPowerSeries p
      (AlgHom.id (LaurentSeries ℂ) (LaurentSeries ℂ))) D e := fun i =>
      ∑ j, TauCeti.NovikovSeries.single 0
        (TauCeti.SuperMvPowerSeries.C p (AlgHom.id (LaurentSeries ℂ) (LaurentSeries ℂ))
          (HahnSeries.C (U i j))) *
        TauCeti.NovikovSeries.single 0
          (TauCeti.SuperMvPowerSeries.X p (AlgHom.id (LaurentSeries ℂ) (LaurentSeries ℂ)) j)
    (∃ σ : TauCeti.NovikovSeries (TauCeti.SuperMvPowerSeries p
      (AlgHom.id (LaurentSeries ℂ) (LaurentSeries ℂ))) D e →+*
        TauCeti.NovikovSeries (TauCeti.SuperMvPowerSeries p
          (AlgHom.id (LaurentSeries ℂ) (LaurentSeries ℂ))) D e,
      ∀ a, NovikovSuperSubstitution p e lin a (σ a)) →
    (∀ (d : D) (m : K →₀ ℕ) (k z : ℤ),
      (∑ i, ((-1 : ℂ) ^ (TauCeti.oddDegree p m * δ i) *
        ((((M' i).coeff d).coeff m).coeff k).coeff z) • b i) =
        ∑ n ∈ Finset.finsuppAntidiag (Finset.univ : Finset K) (Finsupp.degree m),
          ((((n.support.sort).map fun i =>
              (∑ j, U i j • TauCeti.SuperMvPowerSeries.X p (AlgHom.id ℂ ℂ) j) ^ n i).prod).coeff m) •
          ∑ i, ((-1 : ℂ) ^ (TauCeti.oddDegree p n * δ i) *
            ((((M i).coeff d).coeff n).coeff k).coeff z) • b i) →
    ∀ i, IsLoopBulkSubstitution p e lin (M i) (M' i) := by
  classical
  rintro lin ⟨σ, hσ⟩ hc i
  rw [isLoopBulkSubstitution_iff_loopCoeffHom p e lin σ hσ]
  intro z
  refine NovikovSeries.ext fun d => SuperMvPowerSeries.ext (funext fun m =>
    HahnSeries.ext (funext fun k => ?_))
  rw [novikovSuperSubstitution_lin_coeff p e U (hσ _), loopCoeffHom_coeff]
  symm
  have he := congrArg (b.coord i) (hc d m k z)
  have re (a : J → ℂ) : b.coord i (∑ j, a j • b j) = a i := by
    rw [map_sum]
    simp [Module.Basis.coord_apply, Finsupp.single_apply]
  rw [re, map_sum] at he
  simp only [map_smul, re, smul_eq_mul] at he
  apply mul_left_cancel₀ (pow_ne_zero (TauCeti.oddDegree p m * δ i) (neg_ne_zero.mpr one_ne_zero : (-1 : ℂ) ≠ 0))
  rw [he, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [loopCoeffHom_coeff]
  by_cases h : (((n.support.sort).map fun i =>
      (∑ j, U i j • TauCeti.SuperMvPowerSeries.X p (AlgHom.id ℂ ℂ) j) ^ n i).prod).coeff m = 0
  · simp only [h, zero_mul, mul_zero]
  · rw [orderedMonomial_linear_preserves_oddDegree p U hU n m h, mul_left_comm]

end HodgeAtoms

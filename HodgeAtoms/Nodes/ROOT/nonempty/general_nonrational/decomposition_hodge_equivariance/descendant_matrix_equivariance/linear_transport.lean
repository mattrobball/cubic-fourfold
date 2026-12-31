module

public import HodgeAtoms.Nodes.«def».iritani.descendant_matrix_evaluation
public import HodgeAtoms.Nodes.«def».iritani.loop_bulk_substitution
public import Mathlib.Data.Matrix.Basic
import HodgeAtoms.Nodes.«def».iritani.descendant_matrix_evaluation.api
import HodgeAtoms.Nodes.«def».iritani.descendant_coefficient_family.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.bulk_series_linear_subst.linear_subst_coeff
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.descendant_matrix_equivariance.value_linear
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.descendant_matrix_equivariance.column_converse
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.initial_euler_eigenvalues.graded_basis_coordinate
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.birkhoff_equivariance.inverse_action

public section
open AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open scoped Classical

namespace HodgeAtoms

set_option quotPrecheck false

local notation "𝒮(" p "," e "," A ")" => TauCeti.NovikovSeries
  (TauCeti.SuperMvPowerSeries p (AlgHom.id A A)) _ e

/-- For two descendant matrix evaluations at parameters related by a linear
change of bulk variables, the matrices are related by loop substitution.
This uses the existing scalar substitutions at each loop power. -/
theorem isDescendantMatrixEvaluation_linear_transport
    {J K Λ : Type} [Fintype J] [Fintype K] [LinearOrder K] [AddCommGroup Λ]
    (Y : SmoothProjectiveComplexVariety)
    (b : Module.Basis J ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (degree : K → ℤ) (p : K → ZMod 2) (hp : ∀ i, Odd (degree i) ↔ p i = 1)
    (D : AddSubmonoid Λ) (e : D →+ ℝ)
    (hpos : ∀ d, d ≠ 0 → 0 < e d) (hfin : ∀ C : ℝ, {d | e d < C}.Finite)
    (exponent : effectiveNumericalCurveClasses Y.structureMap → Λ × ℤ)
    (character : effectiveNumericalCurveClasses Y.structureMap → ℂ)
    (U : Matrix K K ℂ) (hU : ∀ i j, U i j ≠ 0 → p i = p j)
    (u u' : J → 𝒮(p,e,LaurentSeries ℂ))
    (M M' : Matrix J J (𝒮(p,e,LaurentSeries (LaurentPolynomial ℂ))))
    (hM : IsDescendantMatrixEvaluation Y b degree p D e exponent character u M)
    (hA : IsDescendantMatrixEvaluation Y b degree p D e exponent character u' M') :
    let lin : K → 𝒮(p,e,LaurentSeries ℂ) := fun i => ∑ j, TauCeti.NovikovSeries.single 0
      (TauCeti.SuperMvPowerSeries.C p (AlgHom.id (LaurentSeries ℂ) (LaurentSeries ℂ))
        (HahnSeries.C (U i j))) *
      TauCeti.NovikovSeries.single 0
        (TauCeti.SuperMvPowerSeries.X p (AlgHom.id (LaurentSeries ℂ) (LaurentSeries ℂ)) j)
    (∀ a, NovikovSuperSubstitution p e lin (u a) (u' a)) →
    ∀ i j, IsLoopBulkSubstitution p e lin (M i j) (M' i j) := by
  intro lin hu
  let C : Matrix K K (LaurentSeries ℂ) := Matrix.of fun i j => HahnSeries.C (U i j)
  have hC (i j : K) (h : C i j ≠ 0) : p i = p j := by
    apply hU i j
    intro h0
    exact h (by simp [C, h0])
  have hlin (i : K) : lin i = ∑ j, C i j • (TauCeti.NovikovSeries.single (0 : D)
      (TauCeti.SuperMvPowerSeries.X p (AlgHom.id (LaurentSeries ℂ) (LaurentSeries ℂ)) j) :
        𝒮(p,e,LaurentSeries ℂ)) := by
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [TauCeti.NovikovSeries.single_mul_single, zero_add, TauCeti.NovikovSeries.smul_single,
      TauCeti.SuperMvPowerSeries.smul_eq_C_mul]
    rfl
  obtain ⟨hz, hh, _⟩ := inverseAction_linear_combination p e C hC lin hlin
  obtain ⟨σ, hσ, _⟩ := inverseAction_operator_of_parity p e hpos hfin lin hz hh
  rw [isDescendantMatrixEvaluation_iff, isDescendantCoefficientFamily_iff] at hM hA
  obtain ⟨δ, hb, hcols⟩ := hM
  obtain ⟨ε, hb', href⟩ := hA
  have hδε : δ = ε := by
    funext j
    by_contra hne
    obtain ⟨x, hx⟩ := hb' j
    have hzero := gradedBasis_repr_of_ne b δ hb (ε j) x j hne
    rw [← hx, Module.Basis.repr_self, Finsupp.single_eq_same] at hzero
    exact one_ne_zero hzero
  subst ε
  let ι := Fintype.equivFin J
  let c := b.reindex ι
  let deg := fun i => δ (ι.symm i)
  have hc : ∀ i, ∃ x, c i = DirectSum.of _ (deg i) x := by
    intro i
    simpa only [c, deg, Module.Basis.reindex_apply] using hb (ι.symm i)
  let τ (v : J → 𝒮(p,e,LaurentSeries ℂ)) (l : Λ × ℤ) (m : K →₀ ℕ) :=
    if h : l.1 ∈ D then ∑ a, ((((v a).coeff ⟨l.1, h⟩).coeff m).coeff l.2) • b a else 0
  let X' := fun i => ∑ j, U i j • TauCeti.SuperMvPowerSeries.X p (AlgHom.id ℂ ℂ) j
  let L := fun n : K →₀ ℕ => (n.support.sort.map fun i => X' i ^ n i).prod
  have ht (l : Λ × ℤ) (m : K →₀ ℕ) :
      τ u' l m = ∑ n ∈ Finset.finsuppAntidiag (Finset.univ : Finset K) m.degree,
        (L n).coeff m • τ u l n := by
    by_cases hl : l.1 ∈ D
    · simp only [τ, dite_eq_left hl, Finset.smul_sum]
      rw [Finset.sum_comm (s := Finset.finsuppAntidiag _ _)]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [novikovSuperSubstitution_lin_coeff p e U (hu a), Finset.sum_smul]
      exact Finset.sum_congr rfl fun _ _ => mul_smul _ _ _
    · simp [τ, hl]
  intro i j
  refine loopBulkSubstitution_of_descendantColumn_linear_coeff p e U hU b δ
    (fun t => M t j) (fun t => M' t j) ⟨σ, hσ⟩ ?_ i
  intro d m k z
  let v (l : Λ × ℤ) (m : K →₀ ℕ) :=
    if l = 0 ∧ m = 0 then Polynomial.C (b j) else 0
  have hv : ∀ l m, m ≠ 0 → v l m = 0 := by
    intro l m hm
    simp [v, hm]
  have hcj := ordinaryFourierSolutionValue_linear_coeff Y degree p hp U hU exponent character
    c deg hc (τ u) (τ u') v hv (hcols j) (href j) (d.val, k) m z ht
  simpa only [dite_eq_left d.property] using hcj

end HodgeAtoms

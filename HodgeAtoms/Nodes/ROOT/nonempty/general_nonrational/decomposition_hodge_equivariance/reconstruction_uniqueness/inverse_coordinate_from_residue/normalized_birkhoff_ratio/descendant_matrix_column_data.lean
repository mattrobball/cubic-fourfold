module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.descendant_matrix_evaluation
public import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_value
import HodgeAtoms.Nodes.«def».iritani.descendant_matrix_evaluation.api
import HodgeAtoms.Nodes.«def».iritani.descendant_coefficient_family.api
import HodgeAtoms.Nodes.def.iritani.ordinary_fourier_solution_value.low_loop_powers
import HodgeAtoms.Nodes.def.iritani.ordinary_fourier_solution_bulk_derivative.support
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.initial_euler_eigenvalues.graded_basis_coordinate
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.inverse_coordinate_from_residue.normalized_birkhoff_ratio.column_parity
public noncomputable section

open AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open scoped Classical

namespace HodgeAtoms

local notation "𝒮(" p "," e "," A ")" => TauCeti.NovikovSeries
  (TauCeti.SuperMvPowerSeries p (AlgHom.id A A)) _ e

/-- A descendant matrix at a point of matching parity has signed ordinary
columns, leading term supported at the origin and row-plus-column parity. -/
theorem descendantMatrix_column_data
    {J K Λ : Type} [Fintype J] [LinearOrder K] [AddCommGroup Λ]
    (Y : SmoothProjectiveComplexVariety)
    [SmoothOfRelativeDimension (TopologicalSpace.dim Y.over.left) Y.structureMap]
    [IsProper (Y.over.left ↘ Spec (.of Complex))]
    [SmoothOfRelativeDimension (TopologicalSpace.dim Y.over.left)
      (Y.over.left ↘ Spec (.of Complex))]
    (b : Module.Basis J ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (degree : K → ℤ) (p : K → ZMod 2) (D : AddSubmonoid Λ) (energy : D →+ ℝ)
    (exponent : effectiveNumericalCurveClasses Y.structureMap → Λ × ℤ)
    (character : effectiveNumericalCurveClasses Y.structureMap → ℂ)
    (u : J → 𝒮(p,energy,LaurentSeries ℂ))
    (M : Matrix J J (𝒮(p,energy,LaurentSeries (LaurentPolynomial ℂ))))
    (hM : IsDescendantMatrixEvaluation Y b degree p D energy exponent character u M)
    (hex : exponent 0 = 0) (hch : character 0 = 1)
    (δ : J → ℕ) (hb : ∀ i, ∃ x, b i = DirectSum.of _ (δ i) x) :
    let coef (i j : J) d m k z := ((((M i j).coeff d).coeff m).coeff k).coeff z
    let τ (l : Λ × ℤ) (m : K →₀ ℕ) :=
      if h : l.1 ∈ D then ∑ a, ((((u a).coeff ⟨l.1,h⟩).coeff m).coeff l.2) • b a else 0
    let col (j : J) (l : Λ × ℤ) (m : K →₀ ℕ) (z : ℤ) :=
      if h : l.1 ∈ D then ∑ i, ((-1 : ℂ) ^ (TauCeti.oddDegree p m * δ i) *
          coef i j ⟨l.1,h⟩ m l.2 z) • b i else 0
    (∀ j, OrdinaryFourierSolutionValue Y degree exponent character τ
      (fun l m => if l = 0 ∧ m = 0 then Polynomial.C (b j) else 0) (col j)) ∧
    (∀ i j d m k, d ≠ 0 ∨ m ≠ 0 → coef i j d m k 0 = 0) ∧
    ((∀ l m n, (τ l m) n ≠ 0 → (TauCeti.oddDegree p m : ZMod 2) = n) →
      ∀ i j d m k z, coef i j d m k z ≠ 0 →
        (TauCeti.oddDegree p m : ZMod 2) = δ i + (δ j : ZMod 2)) := by
  intro coef τ col
  rw [isDescendantMatrixEvaluation_iff, isDescendantCoefficientFamily_iff] at hM
  obtain ⟨δ',hb',hc⟩ := hM
  have he : δ = δ' := by
    funext a
    by_contra hn
    obtain ⟨x, hx⟩ := hb' a
    have hzero := gradedBasis_repr_of_ne b δ hb (δ' a) x a hn
    rw [← hx, Module.Basis.repr_self, Finsupp.single_eq_same] at hzero
    exact one_ne_zero hzero
  subst δ'
  have hn (i j : J) (d : D) (m : K →₀ ℕ) (k z : ℤ) (h : coef i j d m k z ≠ 0) :
      b.repr (col j (d.val,k) m z) i ≠ 0 := by
    simp only [col, dite_eq_left d.property, Module.Basis.repr_sum_self]
    exact mul_ne_zero (pow_ne_zero _ (by norm_num)) h
  have heq (j : J) : (fun (l : Λ × ℤ) (m : K →₀ ℕ) =>
      if l = 0 ∧ m = 0 then Polynomial.C (b j) else 0) = fun l m =>
      @ite _ (l = 0 ∧ m = 0)
        (@instDecidableAnd _ _ (Classical.propDecidable (l = 0)) (inferInstanceAs (Decidable (m = 0))))
        (Polynomial.C (b j)) 0 := by
    funext l m
    by_cases hh : l = 0 ∧ m = 0 <;> simp [hh]
  refine ⟨hc, ?_, ?_⟩
  · intro i j d m k hdm
    by_contra h
    apply hn i j d m k 0 h
    have hne : ¬ ((d.val,k) = (0 : Λ × ℤ) ∧ m = 0) := by
      rintro ⟨he,hm⟩
      exact hdm.elim (fun h => h (Subtype.ext (congrArg Prod.fst he))) (fun h => h hm)
    have hz : col j (d.val,k) m 0 = 0 :=
      (ordinaryFourierSolutionValue_loop_zero Y degree exponent hex character hch τ
        (b j) (col j) (by rw [← heq j]; exact hc j) (d.val,k) m).trans (ite_eq_right hne)
    rw [hz, map_zero, Finsupp.zero_apply]
  intro hτ i j d m k z h
  let o := Fintype.equivFin J
  have ho (a) : ∃ x, (b.reindex o) a = DirectSum.of _ ((δ ∘ o.symm) a) x := by
    rw [Module.Basis.reindex_apply]
    exact hb _
  have hx := bulkRepr_ne_zero_component_ne_zero Y (b.reindex o) (δ ∘ o.symm) ho
    (col j (d.val,k) m z) (o i) (by
      rw [Module.Basis.repr_reindex, Finsupp.equivMapDomain_apply, Equiv.symm_apply_apply]
      exact hn _ _ _ _ _ _ h)
  rw [Function.comp_apply, Equiv.symm_apply_apply] at hx
  exact ordinaryFourierSolutionValue_column_parity Y degree p exponent character τ hτ
    (b.reindex o) (δ ∘ o.symm) ho (b j) (δ j) (hb j) (col j) (by rw [← heq j]; exact hc j)
    (d.val,k) m z (δ i) hx

end HodgeAtoms

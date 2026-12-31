module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.laurent_graded_completion
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.laurent_graded_completion.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_bulk_graded_completion
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.laurent_quantum_modules.center_laurent_quantum_module.laurent_cone_bulk_operators
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.laurent_quantum_modules.center_laurent_quantum_module.laurent_cone_bulk_generators
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.bulk_free_substitution
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_bulk_coefficient_public.coneBulkCoefficient
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_bulk_zero_restriction_public.coneBulkZeroRestriction
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_fixed_decomposition.formal_inversion.coordinate_series.cone_bulk_singleton_coefficient_eq_zero_restriction_derivative
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_fixed_decomposition.substitution_chain_rule.bulk_free_coordinates_dense
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_fixed_decomposition.zero_restriction_invariant_generator
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_fixed_decomposition.cone_bulk_zero_restriction_continuous_alg_hom
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_bulk_zero_restriction_public.coneBulkZeroRestriction.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.pairing_extension.required_data.degreewise_completion_canonical_map

public section

open CategoryTheory
open scoped Classical TensorProduct

namespace HodgeAtoms

open BlowupCoefficientRings

set_option cleanup.letToHave false in
/-- The surviving bulk coefficient statement for the completed algebra itself: for cone-bulk
completion data over the graded Laurent scalars, with the completion topology and canonical
coordinates, a bulk-free substitution `σ` sending each bulk coordinate to `0` or itself and
commuting with the `k`-th bulk derivative (`d k` even) satisfies: the coefficient of `σ y`
at curve class `0`, even monomial `b_k` and empty odd monomial equals the zero restriction
of the `k`-th bulk derivative of `y`. -/
@[blueprint "surviving_bulk_coefficient_core"]
theorem surviving_bulk_coefficient_core
    (degA : ℤ) (hdegA : degA < 0) (laur : LaurentGradedCompletionData ℂ 2 degA)
    {C : Type} [AddCommMonoid C] (degC : C →+ ℤ) (wt : C →+ ℝ)
    (hwt_pos : ∀ q : C, q ≠ 0 → 0 < wt q)
    {d : {k : ℕ // 0 < k} → ℕ}
    (data : @ConeBulkCompletionData ℂ inferInstance laur.1 laur.2.1 laur.2.2.1
      laur.2.2.2.1 C inferInstance degC wt d)
    (k : {k : ℕ // 0 < k}) (hk : Even (d k)) :
    letI : CommRing laur.1 := laur.2.1
    letI : Algebra ℂ laur.1 := laur.2.2.1
    letI : TopologicalSpace (degreewiseBulkCoordinateCompletion data.quotData) :=
      degreewiseCompletionTopology data.quotData
    ∀ (ops : @LaurentConeBulkOperators (degreewiseBulkCoordinateCompletion data.quotData)
        _ _ (degreewiseCompletionTopology data.quotData) C _ d
        (laurentConeBulkGenerators degA laur C degC wt d data).1
        (laurentConeBulkGenerators degA laur C degC wt d data).2.1
        (laurentConeBulkGenerators degA laur C degC wt d data).2.2.1
        (laurentConeBulkGenerators degA laur C degC wt d data).2.2.2)
      (σ : degreewiseBulkCoordinateCompletion data.quotData →ₐ[ℂ]
        degreewiseBulkCoordinateCompletion data.quotData)
      {b' : {l : ℕ // 0 < l} → degreewiseBulkCoordinateCompletion data.quotData}
      (hσ : @IsBulkFreeSubstitution _ _ _ (degreewiseCompletionTopology data.quotData)
        _ _ _ _ _ _ _ ops σ b')
      (hb : ∀ l, b' l = 0 ∨ b' l =
        (laurentConeBulkGenerators degA laur C degC wt d data).2.2.2 l)
      (hcomm : ∀ x, ops.bulkDerivative k (σ x) = σ (ops.bulkDerivative k x))
      (y : degreewiseBulkCoordinateCompletion data.quotData),
      coneBulkCoefficient data 0 (Finsupp.single ⟨k, hk⟩ 1, ∅) (σ y) =
        coneBulkZeroRestriction data (ops.bulkDerivative k y) := by
  classical
  letI : CommRing laur.1 := laur.2.1
  letI : Algebra ℂ laur.1 := laur.2.2.1
  letI : TopologicalSpace (degreewiseBulkCoordinateCompletion data.quotData) :=
    degreewiseCompletionTopology data.quotData
  intro ops σ b' hσ hb hcomm y
  obtain ⟨hσcone, hσfix⟩ := hσ
  obtain ⟨hσcont, -, -, -, hσb⟩ := hσcone
  obtain ⟨E, hEcont, hEeq, hEkill⟩ :=
    coneBulkConstantTerm_levelZeroLift_exists_continuousAlgHom data hwt_pos
  have hEr : ∀ x, E x = coneBulkZeroRestriction data x := by
    intro x
    rw [hEeq x, coneBulkZeroRestriction_def]
  have hodd : ¬ Odd (d k) := fun h => (Nat.not_even_iff_odd.mpr h) hk
  have hLeib : ∀ f g, ops.bulkDerivative k (f * g) =
      ops.bulkDerivative k f * g + f * ops.bulkDerivative k g := by
    intro f g
    rw [ops.bulkDerivative_mul, if_neg hodd]
  have hz : ops.bulkDerivative k (degreewiseCompletionCanonicalMap data.quotData
        (((LaurentCompletionPresentation.polynomialMap laur.2.2.2.2
            (LaurentPolynomial.C Polynomial.X)) ⊗ₜ[ℂ]
          (1 : AddMonoidAlgebra ℂ C)) ⊗ₜ[ℂ]
          (1 : MvPolynomial {a : {n : ℕ // 0 < n} // Even (d a)} ℂ ⊗[ℂ]
            ExteriorAlgebra ℂ ({a : {n : ℕ // 0 < n} // Odd (d a)} →₀ ℂ)))) = 0 :=
    ops.bulkDerivative_z k
  have ha : ops.bulkDerivative k (degreewiseCompletionCanonicalMap data.quotData
        (((LaurentCompletionPresentation.polynomialMap laur.2.2.2.2
            (LaurentPolynomial.T 1)) ⊗ₜ[ℂ]
          (1 : AddMonoidAlgebra ℂ C)) ⊗ₜ[ℂ]
          (1 : MvPolynomial {a : {n : ℕ // 0 < n} // Even (d a)} ℂ ⊗[ℂ]
            ExteriorAlgebra ℂ ({a : {n : ℕ // 0 < n} // Odd (d a)} →₀ ℂ)))) = 0 :=
    ops.bulkDerivative_a k
  have hQ : ∀ c : C, ops.bulkDerivative k (degreewiseCompletionCanonicalMap data.quotData
        ((((1 : laur.1) ⊗ₜ[ℂ] AddMonoidAlgebra.single c (1 : ℂ)) ⊗ₜ[ℂ]
          (1 : MvPolynomial {a : {n : ℕ // 0 < n} // Even (d a)} ℂ ⊗[ℂ]
            ExteriorAlgebra ℂ ({a : {n : ℕ // 0 < n} // Odd (d a)} →₀ ℂ))))) = 0 :=
    fun c => ops.bulkDerivative_Q k c
  have hb' : ∀ l : {k : ℕ // 0 < k},
      ops.bulkDerivative k (degreewiseCompletionCanonicalMap data.quotData
        ((((1 : laur.1) ⊗ₜ[ℂ] (1 : AddMonoidAlgebra ℂ C)) ⊗ₜ[ℂ]
          natBulkGenerator ℂ d l))) = if k = l then 1 else 0 :=
    fun l => ops.bulkDerivative_b k l
  have hstep2 : ∀ w, coneBulkCoefficient data 0 (Finsupp.single ⟨k, hk⟩ 1, ∅) w =
      coneBulkZeroRestriction data (ops.bulkDerivative k w) :=
    coneBulkSingletonCoefficient_eq_zeroRestriction_derivative degA hdegA laur degC wt
      hwt_pos data k hk (ops.bulkDerivative k) (ops.bulkDerivative_continuous k) hLeib
      hz ha hQ hb'
  obtain ⟨-, -, -, hdense⟩ := bulkFreeCoordinatesDense ops
  letI : TopologicalSpace laur.1 := ⊥
  haveI : DiscreteTopology laur.1 := ⟨rfl⟩
  have hfix : ∀ s ∈ {y : degreewiseBulkCoordinateCompletion data.quotData |
        (∀ k, ops.bulkDerivative k y = 0) ∧ ops.parity y = y}, σ s = s :=
    fun s hs => hσfix s hs.1
  have hkill : ∀ l, E ((laurentConeBulkGenerators degA laur C degC wt d data).2.2.2 l) =
      0 := fun l => hEkill l
  have hspan : ∀ l, σ ((laurentConeBulkGenerators degA laur C degC wt d data).2.2.2 l) ∈
      Submodule.span ℂ
        (Set.range (laurentConeBulkGenerators degA laur C degC wt d data).2.2.2) := by
    intro l
    rw [hσb l]
    rcases hb l with h | h
    · rw [h]
      exact Submodule.zero_mem _
    · rw [h]
      exact Submodule.subset_span ⟨l, rfl⟩
  have hstep3 : ∀ x, E (σ x) = E x := fun x =>
    zeroRestrictionGeneratorCriterion E σ hEcont hσcont hdense hfix hkill hspan x
  calc coneBulkCoefficient data 0 (Finsupp.single ⟨k, hk⟩ 1, ∅) (σ y)
      = coneBulkZeroRestriction data (ops.bulkDerivative k (σ y)) := hstep2 (σ y)
    _ = coneBulkZeroRestriction data (σ (ops.bulkDerivative k y)) := by
        rw [hcomm y]
    _ = coneBulkZeroRestriction data (ops.bulkDerivative k y) := by
        rw [← hEr, ← hEr]
        exact hstep3 _

end HodgeAtoms

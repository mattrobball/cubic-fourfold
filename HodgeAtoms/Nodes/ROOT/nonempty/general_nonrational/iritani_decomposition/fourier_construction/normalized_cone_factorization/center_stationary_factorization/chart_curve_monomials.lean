module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.normalized_cone_factorization.center_stationary_factorization.chart_ring_grading
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.normalized_cone_factorization.center_stationary_factorization.chart_ring.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.pairing_extension.required_data.degreewise_completion_canonical_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.pairing_extension.required_data.nat_bulk_generator
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.target_completion.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.pairing_extension.required_data.degreewise_completion_canonical_map.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.bulk_coordinate_completion.countable_super_polynomial_algebra.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_bulk_coefficient.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_to_laurent_embedding.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.child1.finite_bulk_series_helpers
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.auxiliary_descent.connection_intertwiner_derivatives.diagonal_scalar
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.base_map_injective.retained_bulk_coefficient.completion_discard
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.normalized_cone_factorization.center_stationary_factorization.chart_ring_grading.api

public noncomputable section
open scoped TensorProduct DirectSum
open HodgeAtoms.BlowupCoefficientRings
namespace HodgeAtoms
set_option quotPrecheck false
local notation "Pos" => {a : ℕ // 0 < a}
local notation "EvenIdx[" d "]" => {a : Pos // Even (d a)}
local notation "OddIdx[" d "]" => {a : Pos // Odd (d a)}
local notation "BBase[" d "]" =>
  ((MvPolynomial.basisMonomials EvenIdx[d] ℂ).tensorProduct
    (Finsupp.basisSingleOne (R := ℂ) (ι := OddIdx[d])).ExteriorAlgebra)

/-- The bulk factor at the empty index is the unit. -/
theorem chart_empty_bulk_basis (d : Pos → ℕ) :
    BBase[d] (0, ∅) = (1 : NatBulkSuperPolynomialAlgebra ℂ d) := by
  rw [Module.Basis.tensorProduct_apply, MvPolynomial.coe_basisMonomials]
  have hfun : (fun s : EvenIdx[d] →₀ ℕ => MvPolynomial.monomial s (1 : ℂ)) 0 =
      MvPolynomial.monomial (0 : EvenIdx[d] →₀ ℕ) (1 : ℂ) := rfl
  rw [hfun, MvPolynomial.monomial_zero', MvPolynomial.C_1]
  have hext : (Finsupp.basisSingleOne (R := ℂ) (ι := OddIdx[d])).ExteriorAlgebra ∅ = 1 := by
    rw [ExteriorAlgebra.basis_apply]
    exact ExteriorAlgebra.ιMulti_zero_apply _
  rw [hext]
  exact (Algebra.TensorProduct.one_def (R := ℂ) (A := MvPolynomial EvenIdx[d] ℂ)
    (B := ExteriorAlgebra ℂ (OddIdx[d] →₀ ℂ))).symm

variable {Λ : Type} [AddCommGroup Λ] {QW : AddSubmonoid Λ} {degC : ↥QW →+ ℤ}
    {wt : ↥QW →+ ℝ} {d : Pos → ℕ}
    (tgt : @ConeBulkCompletionData ℂ inferInstance chartLaur.1 chartLaur.2.1 chartLaur.2.2.1
      chartLaur.2.2.2.1 ↥QW inferInstance degC wt d)
local notation "raw[" k "," q "]" =>
  ((chartLaurT k ⊗ₜ[ℂ] AddMonoidAlgebra.single q (1 : ℂ)) ⊗ₜ[ℂ]
    (1 : NatBulkSuperPolynomialAlgebra ℂ d))
local notation "mono[" k "," q "]" =>
  ((chartAlgEquiv tgt).symm (degreewiseCompletionCanonicalMap tgt.quotData raw[k,q]))

/-- The chart coefficient of a pure curve monomial can be nonzero only at its own index. -/
theorem chart_curve_monomial_support (k : ℤ) (q : ↥QW)
    (i : ((ℕ × ℤ) × ↥QW) × (EvenIdx[d] →₀ ℕ) × (OddIdx[d] →₀ ℕ))
    (hi : chartCoeffHom tgt i mono[k,q] ≠ 0) : i = (((0, k), q), 0) := by
  classical
  rcases i with ⟨⟨⟨j, l⟩, β⟩, a, o⟩
  by_cases hsq : ∀ b, o b ≤ 1
  · rw [chartCoeffHom_apply_of_le_one tgt _ _ hsq, AlgEquiv.apply_symm_apply,
      coneBulkCoefficient_eq_levelLift, degreewiseCompletionLevelLift_canonicalMap,
      ← chart_empty_bulk_basis d, coneTensorCoefficient_basis] at hi
    by_cases h : (0, ∅) = (a, o.support) ∧ q = β
    · rw [ite_eq_left h, chartLaurT_coeff] at hi
      have hj : j = 0 ∧ l = k := by
        by_contra hn
        rw [ite_eq_right hn] at hi
        exact hi rfl
      have ha : a = 0 := congrArg Prod.fst h.1.symm
      have ho : o = 0 := Finsupp.support_eq_empty.mp (congrArg Prod.snd h.1.symm)
      exact Prod.ext (Prod.ext (Prod.ext hj.1 hj.2) h.2.symm) (Prod.ext ha ho)
    · rw [ite_eq_right h, chartLaurCoeff_zero] at hi
      exact (hi rfl).elim
  · exact (hi (chartCoeffHom_apply_of_not_le_one tgt _ _ hsq)).elim

variable [Finset.HasAntidiagonal ↥QW]

/-- The curve monomial with Laurent power k has bidegree (deg q − 2k, 0). -/
theorem chart_curve_monomial_grading (k : ℤ) (q : ↥QW) :
    mono[k,q] ∈ (chartAmbientStructure tgt).1 (degC q - 2 * k, 0) := by
  classical
  let w := degC q - 2 * k
  have ht : chartLaurT k ∈ chartLaur.grading (-2 * k) := by
    apply laurent_mem_grading_of_coefficient chartLaur.presentation (-2 * k)
    intro j l h
    rw [← chartLaurCoeff_apply, chartLaurT_coeff] at h
    have hj : j = 0 ∧ l = k := by
      by_contra hn
      rw [ite_eq_right hn] at h
      exact h rfl
    rw [hj.1, hj.2, Nat.cast_zero]
    omega
  have hy : raw[k,q] ∈ tgt.grading w := by
    rw [show w = -2 * k + degC q by unfold w; omega]
    exact BlowupCoefficientRings.coneBulkMonomial_mem_grading tgt _ _ ht q
  let y : tgt.grading w := ⟨raw[k,q], hy⟩
  have hs := (isActualConeBulkStructure_iff tgt (chartAlgEquiv tgt) _ _ _).mp
    (chartAmbientStructure_actual tgt)
  apply (hs.1 w 0 _).mpr
  rw [AlgEquiv.apply_symm_apply]
  have hvan : ∀ u, u ≠ w → degreewiseCompletionComponent tgt.quotData
      (degreewiseCompletionCanonicalMap tgt.quotData y.val) u = 0 := by
    intro u hu
    rw [degreewiseCompletionCanonicalMap_of_mem tgt.quotData w y]
    exact DirectSum.of_eq_of_ne (β := fun i => ↥((tgt.quotData.quotientTower i).lim)) w u _ hu
  refine ⟨hvan, ?_⟩
  intro u n
  by_cases hu : u = w
  · subst u
    refine ⟨y, ?_, ?_⟩
    · let f := bulkSuperParityEquiv ℂ d
      have hb : (1 : NatBulkSuperPolynomialAlgebra ℂ d) ∈
          ⨆ i : ℤ, CountableSuperPolynomialAlgebra.homogeneousComponent ℂ d (i, 0) := by
        refine Submodule.mem_iSup_of_mem 0 ?_
        rw [CountableSuperPolynomialAlgebra.homogeneousComponent_def]
        refine Submodule.subset_span ⟨(0, ∅), ?_, chart_empty_bulk_basis d⟩
        change CountableSuperPolynomialAlgebra.monomialBidegree d (0, ∅) = (0, 0)
        rw [CountableSuperPolynomialAlgebra.monomialBidegree_def]
        simp
      exact Submodule.subset_span ⟨chartLaurT k, trivial, AddMonoidAlgebra.single q 1,
        f 1, ⟨1, hb, rfl⟩, rfl⟩
    · change (tgt.quotData.quotientTower w).limπ n (degreewiseCompletionComponent tgt.quotData (degreewiseCompletionCanonicalMap tgt.quotData y.val) w) = _
      rw [degreewiseCompletionCanonicalMap_of_mem tgt.quotData w y]
      apply congrArg ((tgt.quotData.quotientTower w).limπ n)
      exact DirectSum.of_eq_same (β := fun i => ↥((tgt.quotData.quotientTower i).lim)) w _
  · refine ⟨0, Submodule.zero_mem _, ?_⟩
    change (tgt.quotData.quotientTower u).limπ n (degreewiseCompletionComponent tgt.quotData (degreewiseCompletionCanonicalMap tgt.quotData y.val) u) = _
    rw [hvan u hu]
    apply congrArg ((tgt.quotData.quotientTower u).limπ n)
    exact (map_zero _).symm

variable {N : ℕ} (e : Lex (Fin N × ℕ) ≃ Pos)
    (bound : Λ → (Lex (Fin N × ℕ) →₀ ℕ) → ℕ)
    (hb0 : bound 0 0 = 0)
    (hsup : ∀ l ∈ QW, ∀ l' ∈ QW, ∀ m m',
      bound l m + bound l' m' ≤ bound (l + l') (m + m'))

local notation "Chart" => ↥(chartSubalgebra (tgt := tgt) (degC := degC) e bound hb0 hsup)

/-- Character-twisted curve monomials lie in the chart, preserve the assigned degrees,
and tend to zero along the cofinite filter on the source exponents. -/
theorem exists_chart_curve_monomials
    (δ : ℝ) (I : ℕ → Ideal Chart)
    (hI : ∀ n (x : Chart), x ∈ I n ↔ ∀ i, chartCoeffHom tgt i (x : ↥tgt.algebra) ≠ 0 →
      (n : ℝ) * δ ≤ chartIndexWeight wt e bound i)
    (hfin : ∀ B : ℝ, {i |
      i ∈ chartAllowed (dseq := d) (degC := degC) e bound hb0 hsup ∧
        chartIndexWeight wt e bound i < B}.Finite)
    {D : Type} [AddCommMonoid D] (q : D →+ ↥QW) (k : D →+ ℤ)
    (χ : D → ℂ) (hχ0 : χ 0 = 1) (hχ : ∀ a b, χ (a + b) = χ a * χ b)
    (deg : D → ℤ) (hdeg : ∀ a, degC (q a) - 2 * k a = deg a)
    (hpole : ∀ a, -(bound (q a).val 0 : ℤ) ≤ k a)
    (hfib : ∀ x : Λ × ℤ, {a | ((q a).val, k a) = x}.Finite) :
    ∃ m : D → Chart, m 0 = 1 ∧ (∀ a b, m (a + b) = m a * m b) ∧
      (∀ a (r : ℂ), r • m a ∈ chartSubalgebraGrading tgt e bound hb0 hsup (deg a, 0)) ∧
      (∀ n, {a | m a ∉ I n}.Finite) ∧
      ∀ a, chartAlgEquiv tgt (m a : ↥tgt.algebra) =
        χ a • degreewiseCompletionCanonicalMap tgt.quotData raw[k a,q a] := by
  classical
  let idx := fun a : D => ((((0 : ℕ), k a), q a),
    (0 : (EvenIdx[d] →₀ ℕ) × (OddIdx[d] →₀ ℕ)))
  have hal (a : D) : idx a ∈ chartAllowed (dseq := d) (degC := degC) e bound hb0 hsup := by
    apply (chartAllowed_mem_iff (degC := degC) e bound hb0 hsup _).mpr
    refine ⟨rfl, ?_⟩
    simpa only [idx, chartBulkToM_zero] using hpole a
  have hsub (a : D) : mono[k a,q a] ∈ chartSubalgebra tgt e bound hb0 hsup := by
    apply (mem_chartSubalgebra_iff tgt e bound hb0 hsup _).mpr
    intro i hi
    rw [chart_curve_monomial_support tgt _ _ _ hi]
    exact hal a
  let y : D → Chart := fun a => ⟨mono[k a,q a], hsub a⟩
  have hy (a : D) : (y a : ↥tgt.algebra) = mono[k a,q a] := rfl
  have hy0 : y 0 = 1 := by
    apply Subtype.ext
    rw [hy, map_zero, map_zero, chartLaurT_eq, LaurentPolynomial.T_zero, map_one,
      ← AddMonoidAlgebra.one_def, ← Algebra.TensorProduct.one_def,
      ← Algebra.TensorProduct.one_def]
    exact (congrArg (chartAlgEquiv tgt).symm
      (RingHom.map_one (degreewiseCompletionCanonicalMap tgt.quotData).toRingHom)).trans
      (RingHom.map_one (chartAlgEquiv tgt).symm.toAlgHom.toRingHom)
  have hym (a b : D) : y (a + b) = y a * y b := by
    apply Subtype.ext
    rw [Subalgebra.coe_mul, hy, hy, hy, ← map_mul, ← map_mul,
      Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
      AddMonoidAlgebra.single_mul_single, one_mul, one_mul,
      map_add, map_add, chartLaurT_eq, chartLaurT_eq, chartLaurT_eq, LaurentPolynomial.T_add,
      map_mul]
  refine ⟨fun a => χ a • y a, ?_, ?_, ?_, ?_, ?_⟩
  · change χ 0 • y 0 = 1
    rw [hχ0, one_smul, hy0]
  · intro a b
    change χ (a + b) • y (a + b) = (χ a • y a) * (χ b • y b)
    rw [hχ, hym, smul_mul_assoc, mul_smul_comm, smul_smul]
  · intro a r
    apply (mem_chartSubalgebraGrading_iff tgt e bound hb0 hsup _ _).mpr
    rw [Subalgebra.coe_smul, Subalgebra.coe_smul, hy, ← hdeg]
    exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (chart_curve_monomial_grading tgt _ _))
  · intro n
    let read := fun i : ((ℕ × ℤ) × ↥QW) × (EvenIdx[d] →₀ ℕ) × (OddIdx[d] →₀ ℕ) =>
      (i.1.2.val, i.1.1.2)
    have hsmall := (hfin ((n : ℝ) * δ)).image read
    apply (hsmall.preimage' (f := fun a => ((q a).val, k a)) (fun x _ => hfib x)).subset
    intro a ha
    refine ⟨idx a, ⟨hal a, ?_⟩, rfl⟩
    apply not_le.mp
    intro hle
    apply ha
    change χ a • y a ∈ I n
    rw [Algebra.smul_def]
    apply (I n).mul_mem_left
    apply (hI n (y a)).mpr
    intro i hi
    rw [hy] at hi
    rw [chart_curve_monomial_support tgt _ _ _ hi]
    exact hle
  · intro a
    rw [Subalgebra.coe_smul, hy, map_smul, AlgEquiv.apply_symm_apply]

end HodgeAtoms

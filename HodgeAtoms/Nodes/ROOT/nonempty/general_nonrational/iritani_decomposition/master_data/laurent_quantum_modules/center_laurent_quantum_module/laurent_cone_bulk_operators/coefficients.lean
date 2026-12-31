module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_bulk_coefficient.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.target_completion_public.coneBulkCompletedAlgebra
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.laurent_quantum_modules.center_laurent_quantum_module.laurent_cone_bulk_actual
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.laurent_quantum_modules.center_laurent_quantum_module.laurent_cone_bulk_operators
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.laurent_quantum_modules.center_laurent_quantum_module.laurent_cone_bulk_scalar
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.laurent_quantum_modules.center_laurent_quantum_module.laurent_cone_bulk_scalar.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.laurent_quantum_modules.center_laurent_quantum_module.laurent_cone_bulk_generators.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.laurent_quantum_modules.center_laurent_quantum_module.laurent_scalar_reflection
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.laurent_quantum_modules.center_laurent_quantum_module.degreewise_completion_separately_continuous_mul
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.pairing_extension.required_data.degreewise_completion_canonical_map.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.pairing_extension.required_data.degreewise_completion_dense_range
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.pairing_extension.required_data.degreewise_completion_topology.degreewiseCompletionLevelLift_continuous
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.cone_bulk_parity_raw_map_general
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.pairing_extension.required_data.nat_bulk_generator.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.child1.finite_cone_bulk_coefficient_canonical
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_fixed_decomposition.formal_inversion.coordinate_series.laurent_derivation_rigidity
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_similarity.euler_intertwining.child1.cone_bulk_z_coefficient_ext.coefficient_separation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.auxiliary_descent.divisor_directions.curve_derivation_coefficient
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.bulk_free_substitution_exists
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.bulk_free_substitution_unique_actual_t2
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.bulk_free_substitution_helpers
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.bulk_free_substitution_helpers_transport
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.bulk_free_substitution_helpers_scalar
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.bulk_free_substitution_helpers_compare
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.bulk_free_substitution_helpers_trunc
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.bulk_free_substitution_helpers_scalar_coeff
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.bulk_free_substitution_helpers_kernel
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.bulk_free_substitution_helpers_euler
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.infinite_decomposition.all_orders_pairing.identity_limit_uniqueness.bulk_weight_derivative
import TauCeti.LinearAlgebra.ExteriorAlgebra.Contraction
import TauCeti.Algebra.TensorProduct.MapLinear

public section

open CategoryTheory
open scoped TensorProduct

namespace HodgeAtoms

open BlowupCoefficientRings

local notation "EvenIdx[" d "]" => {a : {n : ℕ // 0 < n} // Even (d a)}
local notation "OddIdx[" d "]" => {a : {n : ℕ // 0 < n} // Odd (d a)}
local notation "BulkIndex[" d "]" => ((EvenIdx[d] →₀ ℕ) × Finset OddIdx[d])
local notation "BulkPoly[" R ", " d "]" =>
  (MvPolynomial EvenIdx[d] R ⊗[R] ExteriorAlgebra R (OddIdx[d] →₀ R))
local notation "Raw[" R ", " S ", " M ", " d "]" =>
  ((S ⊗[R] AddMonoidAlgebra R M) ⊗[R] BulkPoly[R, d])

/-- On a presented Laurent cone-and-bulk completion, the parity involution acts on the
coefficient at a bulk monomial by the sign of the number of its odd factors. -/
theorem coneBulkCoefficient_parity
    (degA : ℤ) (hdegA : degA < 0) (laur : LaurentGradedCompletionData ℂ 2 degA)
    (C : Type) [AddCommMonoid C] (degC : C →+ ℤ) (wt : C →+ ℝ)
    (d : {a : ℕ // 0 < a} → ℕ)
    (data : @ConeBulkCompletionData ℂ inferInstance laur.1 laur.2.1
      laur.2.2.1 laur.2.2.2.1 C inferInstance degC wt d) :
    letI : CommRing laur.1 := laur.2.1
    letI : Algebra ℂ laur.1 := laur.2.2.1
    ∀ (A : AlgCat.{0} ℂ) (τ : TopologicalSpace A) (z a : A) (Q : C → A)
      (b : {k : ℕ // 0 < k} → A)
      (_ : LaurentConeBulkCoordinatesOn degA laur C degC wt d data A τ z a Q b)
      (ops : LaurentConeBulkOperators A C d z a Q b)
      (h : A = coneBulkCompletedAlgebra data),
      ∀ (c : C) (mb : BulkIndex[d]) (x : A),
        coneBulkCoefficient data c mb ((eqToIso h).toAlgEquiv (ops.parity x)) =
          ((-1 : ℂ) ^ mb.2.card) •
            coneBulkCoefficient data c mb ((eqToIso h).toAlgEquiv x) := by
  classical
  let : CommRing laur.1 := laur.2.1
  let : Algebra ℂ laur.1 := laur.2.2.1
  intro A τ z a Q b hc ops h
  have hc_keep := hc
  obtain ⟨hA, hτ, hz', ha', hQ', hb'⟩ := hc
  subst hA
  have hτ' := eq_of_heq hτ
  have hz'' := eq_of_heq hz'
  have ha'' := eq_of_heq ha'
  have hQ'' := eq_of_heq hQ'
  have hb'' := eq_of_heq hb'
  subst hτ' hz'' ha'' hQ'' hb''
  let : TopologicalSpace (degreewiseBulkCoordinateCompletion data.quotData : Type) :=
    degreewiseCompletionTopology data.quotData
  have he : ∀ y, (eqToIso h).toAlgEquiv y = y := fun _ => rfl
  intro c mb x
  rw [he, he]
  let : Ring BulkPoly[ℂ, d] := Algebra.TensorProduct.instRing
  let : Algebra ℂ BulkPoly[ℂ, d] := Algebra.TensorProduct.instAlgebra
  let : Ring (laur.1 ⊗[ℂ] AddMonoidAlgebra ℂ C) := Algebra.TensorProduct.instRing
  let : Algebra ℂ (laur.1 ⊗[ℂ] AddMonoidAlgebra ℂ C) := Algebra.TensorProduct.instAlgebra
  let : Ring Raw[ℂ, laur.1, C, d] := Algebra.TensorProduct.instRing
  let : Algebra ℂ Raw[ℂ, laur.1, C, d] := Algebra.TensorProduct.instAlgebra
  let ι := degreewiseCompletionCanonicalMap data.quotData
  -- The parity involution fixes the Laurent scalars of the presented completion.
  let s : laur.1 → (degreewiseBulkCoordinateCompletion data.quotData : Type) :=
    laurentConeBulkScalar degA laur C degC wt d data
  have hsfix : ∀ f : laur.1, ops.parity (s f) = s f := by
    intro f
    have hbf : IsBulkFreeSubstitution ops ops.parity
        (fun k => (-1 : ℂ) ^ d k •
          (laurentConeBulkGenerators degA laur C degC wt d data).2.2.2 k) :=
      ⟨⟨ops.parity_continuous, ops.parity_z, ops.parity_a, ops.parity_Q, ops.parity_b⟩,
        parity_eq_self_of_bulkDerivative_eq_zero ops⟩
    exact hbf.actualScalar_eq degA hdegA laur degC wt data s hc_keep HEq.rfl f
  -- The raw parity algebra endomorphism on polynomials.
  obtain ⟨π, hπ_tmul, hπ_lin, hπ_b⟩ :=
    coneBulkParityRawMap_general_exists ℂ laur.1 C d
  have hπ_one : ∀ sm : laur.1 ⊗[ℂ] AddMonoidAlgebra ℂ C,
      π (sm ⊗ₜ[ℂ] (1 : BulkPoly[ℂ, d])) = sm ⊗ₜ[ℂ] 1 := by
    intro sm
    rw [hπ_tmul]
    simp
  have hπ_scalar : ∀ f : laur.1,
      π (((f ⊗ₜ[ℂ] (1 : AddMonoidAlgebra ℂ C)) ⊗ₜ[ℂ] (1 : BulkPoly[ℂ, d]))) =
        ((f ⊗ₜ[ℂ] (1 : AddMonoidAlgebra ℂ C)) ⊗ₜ[ℂ] 1) := by
    intro f
    exact hπ_one (f ⊗ₜ[ℂ] 1)
  have hπ_curve : ∀ c : C,
      π ((((1 : laur.1) ⊗ₜ[ℂ] AddMonoidAlgebra.single c (1 : ℂ)) ⊗ₜ[ℂ] 1)) =
        (((1 : laur.1) ⊗ₜ[ℂ] AddMonoidAlgebra.single c (1 : ℂ)) ⊗ₜ[ℂ] 1) := by
    intro c
    exact hπ_one (1 ⊗ₜ[ℂ] AddMonoidAlgebra.single c 1)
  -- Both algebra maps on the polynomial algebra agree.
  have hFG : ops.parity.comp ι = ι.comp π := by
    refine Algebra.TensorProduct.ext ?_ ?_
    · refine Algebra.TensorProduct.ext ?_ ?_
      · refine AlgHom.ext fun f => ?_
        simp only [AlgHom.comp_apply, Algebra.TensorProduct.includeLeft_apply]
        change ops.parity (ι ((f ⊗ₜ[ℂ] (1 : AddMonoidAlgebra ℂ C)) ⊗ₜ[ℂ] 1)) =
          ι (π ((f ⊗ₜ[ℂ] (1 : AddMonoidAlgebra ℂ C)) ⊗ₜ[ℂ] 1))
        rw [hπ_scalar f]
        have hs : ι ((f ⊗ₜ[ℂ] (1 : AddMonoidAlgebra ℂ C)) ⊗ₜ[ℂ] 1) = s f :=
          (laurentConeBulkScalar_apply degA laur C degC wt d data f).symm
        rw [hs, hsfix f]
      · refine AddMonoidAlgebra.algHom_ext ?_ ?_
        · intro c
          simp only [AlgHom.comp_apply, Algebra.TensorProduct.includeLeft_apply]
          change ops.parity (ι (((1 : laur.1) ⊗ₜ[ℂ] AddMonoidAlgebra.single c 1) ⊗ₜ[ℂ] 1)) =
            ι (π (((1 : laur.1) ⊗ₜ[ℂ] AddMonoidAlgebra.single c 1) ⊗ₜ[ℂ] 1))
          rw [hπ_curve c]
          have hq : (laurentConeBulkGenerators degA laur C degC wt d data).2.2.1 c =
              ι (((1 : laur.1) ⊗ₜ[ℂ] AddMonoidAlgebra.single c (1 : ℂ)) ⊗ₜ[ℂ] 1) :=
            laurentConeBulkGenerators_curve degA laur C degC wt d data c
          rw [← hq, ops.parity_Q, hq]
        · ext
    · refine Algebra.TensorProduct.ext ?_ ?_
      · refine MvPolynomial.algHom_ext fun i => ?_
        simp only [AlgHom.comp_apply, Algebra.TensorProduct.includeLeft_apply,
          Algebra.TensorProduct.includeRight_apply]
        change ops.parity (ι ((((1 : laur.1) ⊗ₜ[ℂ] (1 : AddMonoidAlgebra ℂ C)) ⊗ₜ[ℂ]
            ((MvPolynomial.X i) ⊗ₜ[ℂ] (1 : ExteriorAlgebra ℂ (OddIdx[d] →₀ ℂ)))))) =
          ι (π ((((1 : laur.1) ⊗ₜ[ℂ] (1 : AddMonoidAlgebra ℂ C)) ⊗ₜ[ℂ]
            ((MvPolynomial.X i) ⊗ₜ[ℂ] (1 : ExteriorAlgebra ℂ (OddIdx[d] →₀ ℂ))))))
        rw [← natBulkGenerator_of_even ℂ d i.1 i.2]
        have hgen : (laurentConeBulkGenerators degA laur C degC wt d data).2.2.2 i.1 =
            ι (((1 : laur.1) ⊗ₜ[ℂ] (1 : AddMonoidAlgebra ℂ C)) ⊗ₜ[ℂ]
              natBulkGenerator ℂ d i.1) :=
          laurentConeBulkGenerators_bulk degA laur C degC wt d data i.1
        have hpb := hπ_b i.1
        rw [← hgen, hpb, map_smul, ← hgen, ops.parity_b]
      · refine ExteriorAlgebra.hom_ext ?_
        refine (Finsupp.basisSingleOne (R := ℂ) (ι := OddIdx[d])).ext fun j => ?_
        simp only [LinearMap.comp_apply, Algebra.TensorProduct.includeRight_apply,
          Algebra.TensorProduct.includeLeft_apply]
        change ops.parity (ι ((((1 : laur.1) ⊗ₜ[ℂ] (1 : AddMonoidAlgebra ℂ C)) ⊗ₜ[ℂ]
            ((1 : MvPolynomial EvenIdx[d] ℂ) ⊗ₜ[ℂ]
              ExteriorAlgebra.ι ℂ (Finsupp.single j (1 : ℂ)))))) =
          ι (π ((((1 : laur.1) ⊗ₜ[ℂ] (1 : AddMonoidAlgebra ℂ C)) ⊗ₜ[ℂ]
            ((1 : MvPolynomial EvenIdx[d] ℂ) ⊗ₜ[ℂ]
              ExteriorAlgebra.ι ℂ (Finsupp.single j (1 : ℂ))))))
        rw [← natBulkGenerator_of_odd ℂ d j.1 j.2]
        have hgen : (laurentConeBulkGenerators degA laur C degC wt d data).2.2.2 j.1 =
            ι (((1 : laur.1) ⊗ₜ[ℂ] (1 : AddMonoidAlgebra ℂ C)) ⊗ₜ[ℂ]
              natBulkGenerator ℂ d j.1) :=
          laurentConeBulkGenerators_bulk degA laur C degC wt d data j.1
        have hpb := hπ_b j.1
        rw [← hgen, hpb, map_smul, ← hgen, ops.parity_b]
  -- The coefficient of the parity image is the parity sign times the coefficient.
  have hπcoeff : ∀ p : Raw[ℂ, laur.1, C, d],
      coneTensorCoefficient (R := ℂ) (S := laur.1) (M := C) d c mb (π p) =
        ((-1 : ℂ) ^ mb.2.card) •
          coneTensorCoefficient (R := ℂ) (S := laur.1) (M := C) d c mb p := by
    let B : Module.Basis BulkIndex[d] ℂ BulkPoly[ℂ, d] :=
      (MvPolynomial.basisMonomials EvenIdx[d] ℂ).tensorProduct
        (Finsupp.basisSingleOne (R := ℂ) (ι := OddIdx[d])).ExteriorAlgebra
    have hB_parity : ∀ m : BulkIndex[d],
        natBulkSuperParityMap ℂ d (B m) = ((-1 : ℂ) ^ m.2.card) • B m := by
      intro m
      rw [Module.Basis.tensorProduct_apply, natBulkSuperParityMap_tmul]
      rw [TauCeti.ExteriorAlgebra.involute_basis]
      simp only [TensorProduct.tmul_smul]
    have hbulk_lin : ∀ b : BulkPoly[ℂ, d],
        B.repr (natBulkSuperParityMap ℂ d b) mb =
          ((-1 : ℂ) ^ mb.2.card) * B.repr b mb := by
      intro b
      rw [← LinearEquiv.coe_toLinearMap B.repr]
      have hfun : (Finsupp.lapply mb).comp
            (B.repr.toLinearMap.comp (natBulkSuperParityMap ℂ d)) =
          ((-1 : ℂ) ^ mb.2.card) •
            ((Finsupp.lapply mb).comp B.repr.toLinearMap) := by
        refine B.ext fun m => ?_
        simp only [LinearMap.comp_apply, LinearMap.smul_apply, Finsupp.lapply_apply]
        rw [hB_parity m]
        simp only [map_smul, Finsupp.smul_apply, smul_eq_mul]
        have hself : B.repr.toLinearMap (B m) = Finsupp.single m (1 : ℂ) := by
          rw [LinearEquiv.coe_toLinearMap]
          exact Module.Basis.repr_self B m
        rw [hself]
        by_cases hm : m = mb
        · subst hm; simp
        · simp [hm]
      simpa only [LinearMap.comp_apply, LinearMap.smul_apply, Finsupp.lapply_apply,
        smul_eq_mul] using
        LinearMap.congr_fun hfun b
    intro p
    rw [hπ_lin p]
    induction p using TensorProduct.inductionOn with
    | add x y hx hy => simp only [map_add, hx, hy, smul_add]
    | tmul u b =>
      induction u using TensorProduct.inductionOn with
      | add u1 u2 h1 h2 => simp only [TensorProduct.add_tmul, map_add, h1, h2, smul_add]
      | tmul f m =>
        simp only [LinearMap.lTensor_tmul, coneTensorCoefficient_tmul]
        rw [hbulk_lin b, mul_smul]
  -- Continuity and density finish the identity on the completion.
  let : TopologicalSpace laur.1 := ⊥
  have : DiscreteTopology laur.1 := ⟨rfl⟩
  have hcoef : Continuous (coneBulkCoefficient data c mb) := by
    have h := degreewiseCompletionLevelLift_continuous data.quotData _ _
      (coneTensorCoefficient_eq_zero_of_mem data c mb)
    exact (funext fun y => coneBulkCoefficient_eq_levelLift data c mb y) ▸ h
  have hdense : DenseRange ι := (degreewiseCompletionDenseRange data.quotData).2
  have hpoly : ∀ p : Raw[ℂ, laur.1, C, d],
      coneBulkCoefficient data c mb (ops.parity (ι p)) =
        ((-1 : ℂ) ^ mb.2.card) • coneBulkCoefficient data c mb (ι p) := by
    intro p
    have hstep : ops.parity (ι p) = ι (π p) := by
      simpa only [AlgHom.comp_apply] using DFunLike.congr_fun hFG p
    rw [hstep, finiteConeBulkCoefficientCanonical data c mb (π p),
      finiteConeBulkCoefficientCanonical data c mb p]
    exact hπcoeff p
  refine congrFun (hdense.equalizer
    (hcoef.comp ops.parity_continuous)
    ((continuous_of_discreteTopology (f := fun y : laur.1 =>
      ((-1 : ℂ) ^ mb.2.card) • y)).comp hcoef) (funext hpoly)) x

/-- On a presented Laurent cone-and-bulk completion, reflection `z ↦ -z` acts on the
coefficients through the coefficientwise reflection map on the Laurent completion. -/
theorem exists_coneBulkCoefficient_reflection
    (degA : ℤ) (hdegA : degA < 0) (laur : LaurentGradedCompletionData ℂ 2 degA)
    (C : Type) [AddCommMonoid C] (degC : C →+ ℤ) (wt : C →+ ℝ)
    (d : {a : ℕ // 0 < a} → ℕ)
    (data : @ConeBulkCompletionData ℂ inferInstance laur.1 laur.2.1
      laur.2.2.1 laur.2.2.2.1 C inferInstance degC wt d) :
    letI : CommRing laur.1 := laur.2.1
    letI : Algebra ℂ laur.1 := laur.2.2.1
    ∀ (A : AlgCat.{0} ℂ) (τ : TopologicalSpace A) (z a : A) (Q : C → A)
      (b : {k : ℕ // 0 < k} → A)
      (_ : LaurentConeBulkCoordinatesOn degA laur C degC wt d data A τ z a Q b)
      (ops : LaurentConeBulkOperators A C d z a Q b)
      (h : A = coneBulkCompletedAlgebra data),
      ∃ rho : laur.1 →ₗ[ℂ] laur.1,
        (∀ (j : ℕ) (k : ℤ) (f : laur.1),
          laur.2.2.2.2.1.2.2 j k (rho f) =
            (-1 : ℂ) ^ j * laur.2.2.2.2.1.2.2 j k f) ∧
        ∀ (c : C) (mb : BulkIndex[d]) (x : A),
          coneBulkCoefficient data c mb ((eqToIso h).toAlgEquiv (ops.reflect x)) =
            rho (coneBulkCoefficient data c mb ((eqToIso h).toAlgEquiv x)) := by
  classical
  let : CommRing laur.1 := laur.2.1
  let : Algebra ℂ laur.1 := laur.2.2.1
  intro A τ z a Q b hc ops h
  have hc_keep := hc
  obtain ⟨hA, hτ, hz', ha', hQ', hb'⟩ := hc
  subst hA
  have hτ' := eq_of_heq hτ
  have hz'' := eq_of_heq hz'
  have ha'' := eq_of_heq ha'
  have hQ'' := eq_of_heq hQ'
  have hb'' := eq_of_heq hb'
  subst hτ' hz'' ha'' hQ'' hb''
  let : TopologicalSpace (degreewiseBulkCoordinateCompletion data.quotData : Type) :=
    degreewiseCompletionTopology data.quotData
  have he : ∀ y, (eqToIso h).toAlgEquiv y = y := fun _ => rfl
  obtain ⟨reflectAlg, hreflect_grad, hreflect_coeff, hreflect_z, hreflect_a⟩ :=
    laurentScalarReflection_exists degA laur
  -- The actual presentation inside `ops`.
  obtain ⟨degA', hdegA', laur', hlaur', degC', wt', hwt', data', hdata', s', c', hc',
    hcoords', hscalar', hreflect', hpar', hzE', hbulk', hcurve'⟩ := ops.actual
  let : CommRing laur'.1 := laur'.2.1
  let : Algebra ℂ laur'.1 := laur'.2.2.1
  have hc'_sub : c' = fun (j : ℕ) (k : ℤ) (f : laur'.1) =>
      laur'.2.2.2.2.1.2.2 j k f := hc'
  subst hc'
  -- Transferred scalar inclusions for the header and actual presentations.
  obtain ⟨S, ψ, hSprop, hSz, hSa, hSψ, hinjψ⟩ :=
    @exists_transported_laurentScalar
      (↑(degreewiseBulkCoordinateCompletion data.quotData) : Type)
      (degreewiseBulkCoordinateCompletion data.quotData).isRing
      (degreewiseBulkCoordinateCompletion data.quotData).isAlgebra
      (degreewiseCompletionTopology data.quotData)
      C inferInstance d
      (laurentConeBulkGenerators degA laur C degC wt d data).1
      (laurentConeBulkGenerators degA laur C degC wt d data).2.1
      (laurentConeBulkGenerators degA laur C degC wt d data).2.2.1
      (laurentConeBulkGenerators degA laur C degC wt d data).2.2.2
      degA laur degC wt data hc_keep
  obtain ⟨S', ψ', hS'prop, hS'z, hS'a, hS'ψ, hinjψ'⟩ :=
    @exists_transported_laurentScalar
      (↑(degreewiseBulkCoordinateCompletion data.quotData) : Type)
      (degreewiseBulkCoordinateCompletion data.quotData).isRing
      (degreewiseBulkCoordinateCompletion data.quotData).isAlgebra
      (degreewiseCompletionTopology data.quotData)
      C inferInstance d
      (laurentConeBulkGenerators degA laur C degC wt d data).1
      (laurentConeBulkGenerators degA laur C degC wt d data).2.1
      (laurentConeBulkGenerators degA laur C degC wt d data).2.2.1
      (laurentConeBulkGenerators degA laur C degC wt d data).2.2.2
      degA' laur' degC' wt' data' hcoords'
  have hS_poly : ∀ q : LaurentPolynomial (Polynomial ℂ),
      S (laur.presentation.polynomialMap q) = S' (laur'.presentation.polynomialMap q) :=
    fun q => laurentScalar_polynomialMap_eq laur.presentation laur'.presentation S S'
      (hSz.trans hS'z.symm) (hSa.trans hS'a.symm) q
  -- The two presentations force the same negative degree of `a`.
  have hdeg : degA = degA' := by
    let n := degA'.natAbs
    have hnpos : 0 < n := Int.natAbs_pos.mpr (ne_of_lt hdegA')
    obtain ⟨τ1, hτ1⟩ := exists_inv_one_sub_of_laurentScalar hdegA'
      laur.presentation laur'.presentation data S S' ψ hS_poly hSψ
    have hdeg1 := degA_eq_of_mul_one_sub_zpow_asq_eq_one hdegA
      laur.presentation n hnpos τ1 hτ1
    have hdeg2 : degA' = -(n : ℤ) := by
      simp only [n]
      omega
    omega
  subst hdeg
  -- Coefficient-preserving transfer of Laurent scalars.
  obtain ⟨τ₀, hτ₀_coeff, hτ₀_add⟩ :=
    exists_coefficient_transfer hdegA laur.presentation laur'.presentation
  have hτ_scalar : ∀ f : laur.1, S f = S' (τ₀ f) := by
    have hn : ((degA.natAbs : ℕ) : ℤ) = -degA := by omega
    let u : ℕ → LaurentPolynomial (Polynomial ℂ) := fun M =>
      LaurentPolynomial.C (Polynomial.X ^ (degA.natAbs * M)) *
        LaurentPolynomial.T (2 * (M : ℤ))
    have hpoly : ∀ q : LaurentPolynomial (Polynomial ℂ),
        τ₀ (laur.presentation.polynomialMap q) = laur'.presentation.polynomialMap q := by
      intro q
      apply sub_eq_zero.mp
      apply laur'.presentation.eq_zero_of_coefficient
      intro j k
      rw [map_sub, hτ₀_coeff, coefficient_polynomialMap hdegA,
        coefficient_polynomialMap hdegA, sub_self]
    have hmul : ∀ (M : ℕ) (h : laur.1),
        τ₀ (laur.presentation.polynomialMap (u M) * h) =
          laur'.presentation.polynomialMap (u M) * τ₀ h := by
      intro M h
      apply sub_eq_zero.mp
      apply laur'.presentation.eq_zero_of_coefficient
      intro j k
      rw [map_sub, hτ₀_coeff,
        coefficient_polynomialMap_monomial_mul_general hdegA laur.presentation,
        coefficient_polynomialMap_monomial_mul_general hdegA laur'.presentation,
        hτ₀_coeff, sub_self]
    have hmonmem : ∀ (j : ℕ) (k : ℤ),
        laur'.presentation.polynomialMap
          (LaurentPolynomial.C (Polynomial.X ^ j) * LaurentPolynomial.T k) ∈
          laur'.2.2.2.1 ((j : ℤ) * 2 + k * degA) := by
      intro j k
      have hhom : ∀ (k' : ℤ) (j' : ℕ),
          ((LaurentPolynomial.C ((Polynomial.X : Polynomial ℂ) ^ j) *
            LaurentPolynomial.T k).coeff k').coeff j' ≠ 0 →
          (j' : ℤ) * 2 + k' * degA = (j : ℤ) * 2 + k * degA := by
        intro k' j' hne
        rw [LaurentPolynomial.coeff_C_mul_T] at hne
        by_cases hk : k = k'
        · rw [ite_eq_left hk, Polynomial.coeff_X_pow] at hne
          by_cases hj : j' = j
          · rw [hj, hk]
          · rw [ite_eq_right hj] at hne
            exact absurd rfl hne
        · rw [ite_eq_right hk] at hne
          exact absurd (Polynomial.coeff_zero j') hne
      rw [laur'.presentation.polynomialMap_eq _ ⟨_, hhom⟩]
      exact (laur'.presentation.degreeEquiv _ _).2
    have hdiv : ∀ (f : laur.1) (M : ℕ), ∃ h : laur.1,
        S f - S' (τ₀ f) =
          (S h - S' (τ₀ h)) * S' (laur'.presentation.polynomialMap (u M)) := by
      intro f M
      obtain ⟨q, h, hf⟩ := exists_polynomialMap_add_pow_mul hdegA laur.presentation
        f degA.natAbs M hn
      refine ⟨h, ?_⟩
      have h1 : S f = S' (laur'.presentation.polynomialMap q) +
          S h * S' (laur'.presentation.polynomialMap (u M)) := by
        rw [hf, map_add, hS_poly, mul_comm (laur.presentation.polynomialMap _) h,
          map_mul, hS_poly]
      have h2 : S' (τ₀ f) = S' (laur'.presentation.polynomialMap q) +
          S' (τ₀ h) * S' (laur'.presentation.polynomialMap (u M)) := by
        rw [hf, hτ₀_add, hpoly, hmul, map_add,
          mul_comm (laur'.presentation.polynomialMap (u M)) (τ₀ h), map_mul]
      rw [h1, h2, sub_mul]
      abel
    intro f
    apply sub_eq_zero.mp
    apply hinjψ'
    rw [map_zero]
    refine coneBulkCoefficient_separation data' (ψ' (S f - S' (τ₀ f))) fun c mb => ?_
    refine laur'.presentation.eq_zero_of_coefficient _ fun j k => ?_
    obtain ⟨h, hh⟩ := hdiv f (j + 1)
    have hjn : ¬ degA.natAbs * (j + 1) ≤ j := by
      have h1 : 1 ≤ degA.natAbs := Int.natAbs_pos.mpr (ne_of_lt hdegA)
      have h2 := Nat.mul_le_mul_right (j + 1) h1
      omega
    have hcoeff := coneBulkCoefficient_mul_scalar data' c mb _
      ⟨_, hmonmem (degA.natAbs * (j + 1)) (2 * ((j + 1 : ℕ) : ℤ))⟩
      (ψ' (S h - S' (τ₀ h)))
    rw [hh, map_mul, hS'ψ]
    refine (congrArg (laur'.presentation.coefficient j k)
      (hcoeff.trans (mul_comm _ _))).trans ?_
    rw [coefficient_polynomialMap_monomial_mul_general hdegA laur'.presentation]
    exact ite_eq_right hjn
  -- Reflection acts on the presented Laurent scalars through `reflectAlg`.
  have hscalar_refl : ∀ f : laur.1,
      ops.reflect (laurentConeBulkScalar degA laur C degC wt d data f) =
        laurentConeBulkScalar degA laur C degC wt d data (reflectAlg f) := by
    intro f
    have hsS : ∀ g : laur.1,
        laurentConeBulkScalar degA laur C degC wt d data g = S g :=
      fun g => hSprop (laurentConeBulkScalar degA laur C degC wt d data) HEq.rfl g
    have hsS' : ∀ g, s' g = S' g :=
      fun g => hS'prop s' hscalar' g
    obtain ⟨g, hg_coeff, hg_refl⟩ := hreflect' (τ₀ f)
    have hgeq : g = τ₀ (reflectAlg f) := by
      apply sub_eq_zero.mp
      apply laur'.presentation.eq_zero_of_coefficient
      intro j k
      have hgc' : laur'.presentation.coefficient j k g =
          (-1 : ℂ) ^ j * laur'.presentation.coefficient j k (τ₀ f) := hg_coeff j k
      rw [map_sub, hgc', hτ₀_coeff f j k, hτ₀_coeff (reflectAlg f) j k,
        hreflect_coeff j k f]
      ring
    calc
      ops.reflect (laurentConeBulkScalar degA laur C degC wt d data f)
          = ops.reflect (S f) := by rw [hsS f]
      _ = ops.reflect (s' (τ₀ f)) := by
        rw [hsS']
        exact congrArg ops.reflect (hτ_scalar f)
      _ = s' g := hg_refl
      _ = s' (τ₀ (reflectAlg f)) := by rw [hgeq]
      _ = S' (τ₀ (reflectAlg f)) := hsS' _
      _ = S (reflectAlg f) := (hτ_scalar (reflectAlg f)).symm
      _ = laurentConeBulkScalar degA laur C degC wt d data (reflectAlg f) :=
        (hsS (reflectAlg f)).symm
  let : Ring BulkPoly[ℂ, d] := Algebra.TensorProduct.instRing
  let : Algebra ℂ BulkPoly[ℂ, d] := Algebra.TensorProduct.instAlgebra
  let : Ring (laur.1 ⊗[ℂ] AddMonoidAlgebra ℂ C) := Algebra.TensorProduct.instRing
  let : Algebra ℂ (laur.1 ⊗[ℂ] AddMonoidAlgebra ℂ C) := Algebra.TensorProduct.instAlgebra
  let : Ring Raw[ℂ, laur.1, C, d] := Algebra.TensorProduct.instRing
  let : Algebra ℂ Raw[ℂ, laur.1, C, d] := Algebra.TensorProduct.instAlgebra
  let ι := degreewiseCompletionCanonicalMap data.quotData
  -- The raw scalar reflection on polynomial algebras.
  let πR : Raw[ℂ, laur.1, C, d] →ₐ[ℂ] Raw[ℂ, laur.1, C, d] :=
    Algebra.TensorProduct.map
      (Algebra.TensorProduct.map reflectAlg (AlgHom.id ℂ (AddMonoidAlgebra ℂ C)))
      (AlgHom.id ℂ (NatBulkSuperPolynomialAlgebra ℂ d))
  have hπR_scalar : ∀ f : laur.1,
      πR (((f ⊗ₜ[ℂ] (1 : AddMonoidAlgebra ℂ C)) ⊗ₜ[ℂ] (1 : BulkPoly[ℂ, d]))) =
        (((reflectAlg f ⊗ₜ[ℂ] (1 : AddMonoidAlgebra ℂ C)) ⊗ₜ[ℂ] 1)) := by
    intro f
    rw [show πR (((f ⊗ₜ[ℂ] (1 : AddMonoidAlgebra ℂ C)) ⊗ₜ[ℂ] (1 : BulkPoly[ℂ, d]))) =
      (Algebra.TensorProduct.map reflectAlg (AlgHom.id ℂ (AddMonoidAlgebra ℂ C)))
        (f ⊗ₜ[ℂ] (1 : AddMonoidAlgebra ℂ C)) ⊗ₜ[ℂ] (1 : BulkPoly[ℂ, d]) from
      Algebra.TensorProduct.map_tmul _ _ _ _]
    rw [Algebra.TensorProduct.map_tmul]
    simp
  have hπR_curve : ∀ c : C,
      πR ((((1 : laur.1) ⊗ₜ[ℂ] AddMonoidAlgebra.single c (1 : ℂ)) ⊗ₜ[ℂ] 1)) =
        (((1 : laur.1) ⊗ₜ[ℂ] AddMonoidAlgebra.single c (1 : ℂ)) ⊗ₜ[ℂ] 1) := by
    intro c
    rw [show πR ((((1 : laur.1) ⊗ₜ[ℂ] AddMonoidAlgebra.single c (1 : ℂ)) ⊗ₜ[ℂ] 1)) =
      (Algebra.TensorProduct.map reflectAlg (AlgHom.id ℂ (AddMonoidAlgebra ℂ C)))
        ((1 : laur.1) ⊗ₜ[ℂ] AddMonoidAlgebra.single c (1 : ℂ)) ⊗ₜ[ℂ]
          (1 : BulkPoly[ℂ, d]) from
      Algebra.TensorProduct.map_tmul _ _ _ _]
    rw [Algebra.TensorProduct.map_tmul]
    simp
  have hπR_unit : ∀ b : BulkPoly[ℂ, d],
      πR ((((1 : laur.1) ⊗ₜ[ℂ] (1 : AddMonoidAlgebra ℂ C)) ⊗ₜ[ℂ] b)) =
        (((1 : laur.1) ⊗ₜ[ℂ] (1 : AddMonoidAlgebra ℂ C)) ⊗ₜ[ℂ] b) := by
    intro b
    rw [show πR ((((1 : laur.1) ⊗ₜ[ℂ] (1 : AddMonoidAlgebra ℂ C)) ⊗ₜ[ℂ] b)) =
      (Algebra.TensorProduct.map reflectAlg (AlgHom.id ℂ (AddMonoidAlgebra ℂ C)))
        ((1 : laur.1) ⊗ₜ[ℂ] (1 : AddMonoidAlgebra ℂ C)) ⊗ₜ[ℂ] b from
      Algebra.TensorProduct.map_tmul _ _ _ _]
    rw [Algebra.TensorProduct.map_tmul]
    simp
  have hFG : ops.reflect.comp ι = ι.comp πR := by
    refine Algebra.TensorProduct.ext ?_ ?_
    · refine Algebra.TensorProduct.ext ?_ ?_
      · refine AlgHom.ext fun f => ?_
        simp only [AlgHom.comp_apply, Algebra.TensorProduct.includeLeft_apply]
        change ops.reflect (ι ((f ⊗ₜ[ℂ] (1 : AddMonoidAlgebra ℂ C)) ⊗ₜ[ℂ] 1)) =
          ι (πR ((f ⊗ₜ[ℂ] (1 : AddMonoidAlgebra ℂ C)) ⊗ₜ[ℂ] 1))
        rw [hπR_scalar f]
        have hs : ∀ g : laur.1,
            ι ((g ⊗ₜ[ℂ] (1 : AddMonoidAlgebra ℂ C)) ⊗ₜ[ℂ] 1) =
              laurentConeBulkScalar degA laur C degC wt d data g :=
          fun g => (laurentConeBulkScalar_apply degA laur C degC wt d data g).symm
        rw [hs f, hs (reflectAlg f), hscalar_refl f]
      · refine AddMonoidAlgebra.algHom_ext ?_ ?_
        · intro c
          simp only [AlgHom.comp_apply, Algebra.TensorProduct.includeLeft_apply]
          change ops.reflect (ι (((1 : laur.1) ⊗ₜ[ℂ] AddMonoidAlgebra.single c 1) ⊗ₜ[ℂ] 1)) =
            ι (πR (((1 : laur.1) ⊗ₜ[ℂ] AddMonoidAlgebra.single c 1) ⊗ₜ[ℂ] 1))
          rw [hπR_curve c]
          have hq : (laurentConeBulkGenerators degA laur C degC wt d data).2.2.1 c =
              ι (((1 : laur.1) ⊗ₜ[ℂ] AddMonoidAlgebra.single c (1 : ℂ)) ⊗ₜ[ℂ] 1) :=
            laurentConeBulkGenerators_curve degA laur C degC wt d data c
          rw [← hq, ops.reflect_Q, hq]
        · ext
    · refine Algebra.TensorProduct.ext ?_ ?_
      · refine MvPolynomial.algHom_ext fun i => ?_
        simp only [AlgHom.comp_apply, Algebra.TensorProduct.includeLeft_apply,
          Algebra.TensorProduct.includeRight_apply]
        change ops.reflect (ι ((((1 : laur.1) ⊗ₜ[ℂ] (1 : AddMonoidAlgebra ℂ C)) ⊗ₜ[ℂ]
            ((MvPolynomial.X i) ⊗ₜ[ℂ] (1 : ExteriorAlgebra ℂ (OddIdx[d] →₀ ℂ)))))) =
          ι (πR ((((1 : laur.1) ⊗ₜ[ℂ] (1 : AddMonoidAlgebra ℂ C)) ⊗ₜ[ℂ]
            ((MvPolynomial.X i) ⊗ₜ[ℂ] (1 : ExteriorAlgebra ℂ (OddIdx[d] →₀ ℂ))))))
        rw [← natBulkGenerator_of_even ℂ d i.1 i.2, hπR_unit]
        have hgen : (laurentConeBulkGenerators degA laur C degC wt d data).2.2.2 i.1 =
            ι (((1 : laur.1) ⊗ₜ[ℂ] (1 : AddMonoidAlgebra ℂ C)) ⊗ₜ[ℂ]
              natBulkGenerator ℂ d i.1) :=
          laurentConeBulkGenerators_bulk degA laur C degC wt d data i.1
        rw [← hgen, ops.reflect_b, hgen]
      · refine ExteriorAlgebra.hom_ext ?_
        refine (Finsupp.basisSingleOne (R := ℂ) (ι := OddIdx[d])).ext fun j => ?_
        simp only [LinearMap.comp_apply, Algebra.TensorProduct.includeRight_apply,
          Algebra.TensorProduct.includeLeft_apply]
        change ops.reflect (ι ((((1 : laur.1) ⊗ₜ[ℂ] (1 : AddMonoidAlgebra ℂ C)) ⊗ₜ[ℂ]
            ((1 : MvPolynomial EvenIdx[d] ℂ) ⊗ₜ[ℂ]
              ExteriorAlgebra.ι ℂ (Finsupp.single j (1 : ℂ)))))) =
          ι (πR ((((1 : laur.1) ⊗ₜ[ℂ] (1 : AddMonoidAlgebra ℂ C)) ⊗ₜ[ℂ]
            ((1 : MvPolynomial EvenIdx[d] ℂ) ⊗ₜ[ℂ]
              ExteriorAlgebra.ι ℂ (Finsupp.single j (1 : ℂ))))))
        rw [← natBulkGenerator_of_odd ℂ d j.1 j.2, hπR_unit]
        have hgen : (laurentConeBulkGenerators degA laur C degC wt d data).2.2.2 j.1 =
            ι (((1 : laur.1) ⊗ₜ[ℂ] (1 : AddMonoidAlgebra ℂ C)) ⊗ₜ[ℂ]
              natBulkGenerator ℂ d j.1) :=
          laurentConeBulkGenerators_bulk degA laur C degC wt d data j.1
        rw [← hgen, ops.reflect_b, hgen]
  -- The coefficient of the reflected polynomial is the reflected coefficient.
  have hπR_coeff : ∀ (c : C) (mb : BulkIndex[d]) (p : Raw[ℂ, laur.1, C, d]),
      coneTensorCoefficient (R := ℂ) (S := laur.1) (M := C) d c mb (πR p) =
        reflectAlg (coneTensorCoefficient (R := ℂ) (S := laur.1) (M := C) d c mb p) := by
    intro c mb p
    have hlin : ∀ x : Raw[ℂ, laur.1, C, d],
        πR x = TensorProduct.map (TensorProduct.map reflectAlg.toLinearMap LinearMap.id)
          LinearMap.id x := by
      intro x
      have hinner : ∀ y : laur.1 ⊗[ℂ] AddMonoidAlgebra ℂ C,
          (Algebra.TensorProduct.map reflectAlg
            (AlgHom.id ℂ (AddMonoidAlgebra ℂ C))).toLinearMap y =
          TensorProduct.map reflectAlg.toLinearMap LinearMap.id y := by
        intro y
        rw [show (Algebra.TensorProduct.map reflectAlg
            (AlgHom.id ℂ (AddMonoidAlgebra ℂ C))).toLinearMap y =
          (Algebra.TensorProduct.map reflectAlg
            (AlgHom.id ℂ (AddMonoidAlgebra ℂ C))) y from rfl]
        rw [Algebra.TensorProduct.map_apply_eq_map, AlgHom.toLinearMap_id]
      rw [show πR x = (Algebra.TensorProduct.map
          (Algebra.TensorProduct.map reflectAlg
            (AlgHom.id ℂ (AddMonoidAlgebra ℂ C)))
          (AlgHom.id ℂ (NatBulkSuperPolynomialAlgebra ℂ d))) x from rfl]
      rw [Algebra.TensorProduct.map_apply_eq_map, AlgHom.toLinearMap_id]
      rw [show (Algebra.TensorProduct.map reflectAlg
          (AlgHom.id ℂ (AddMonoidAlgebra ℂ C))).toLinearMap =
        TensorProduct.map reflectAlg.toLinearMap LinearMap.id from LinearMap.ext hinner]
    rw [hlin p]
    exact coneTensorCoefficient_map d c mb reflectAlg.toLinearMap p
  refine ⟨reflectAlg.toLinearMap, ?_, ?_⟩
  · intro j k f
    exact hreflect_coeff j k f
  · intro c mb x
    rw [he, he]
    let : TopologicalSpace laur.1 := ⊥
    have : DiscreteTopology laur.1 := ⟨rfl⟩
    have hcoef : Continuous (coneBulkCoefficient data c mb) := by
      have h := degreewiseCompletionLevelLift_continuous data.quotData _ _
        (coneTensorCoefficient_eq_zero_of_mem data c mb)
      exact (funext fun y => coneBulkCoefficient_eq_levelLift data c mb y) ▸ h
    have hdense : DenseRange ι := (degreewiseCompletionDenseRange data.quotData).2
    have hpoly : ∀ p : Raw[ℂ, laur.1, C, d],
        coneBulkCoefficient data c mb (ops.reflect (ι p)) =
          reflectAlg.toLinearMap (coneBulkCoefficient data c mb (ι p)) := by
      intro p
      have hstep : ops.reflect (ι p) = ι (πR p) := by
        simpa only [AlgHom.comp_apply] using DFunLike.congr_fun hFG p
      rw [hstep, finiteConeBulkCoefficientCanonical data c mb (πR p),
        finiteConeBulkCoefficientCanonical data c mb p]
      exact hπR_coeff c mb p
    refine congrFun (hdense.equalizer
      (hcoef.comp ops.reflect_continuous)
      ((continuous_of_discreteTopology (f := fun y : laur.1 => reflectAlg.toLinearMap y)).comp
        hcoef) (funext hpoly)) x

end HodgeAtoms

module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.laurent_quantum_modules.center_laurent_quantum_module.laurent_cone_bulk_scalar.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.laurent_quantum_modules.center_laurent_quantum_module.laurent_cone_bulk_generators.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.pairing_extension.required_data.degreewise_completion_topology
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_bulk_graded_completion
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.cone_bulk_super_parity
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.cone_bulk_parity_raw_map_general
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.cone_bulk_parity_lTensor_preserves_grading_general
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.pairing_extension.required_data.nat_bulk_generator.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.quotient_completion_lift_continuous
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.quotient_completion_lift_extends
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.quotient_completion_lift_map_mul
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.quotient_completion_lift_scalar_unit

@[expose] public section

open CategoryTheory

namespace HodgeAtoms

open BlowupCoefficientRings

set_option cleanup.letToHave false in
/-- The odd-coordinate parity operator on the degreewise completion of the Laurent cone-and-bulk
algebra: a continuous complex algebra homomorphism fixing every Laurent scalar and every curve
generator and acting by `(-1)^(d k)` on the bulk generator `b_k`. -/
@[blueprint "laurent_cone_bulk_parity"]
theorem laurentConeBulkParity_exists
    (degA : ℤ) (laur : LaurentGradedCompletionData ℂ 2 degA)
    (C : Type) [AddCommMonoid C] (degC : C →+ ℤ) (wt : C →+ ℝ)
    (d : {a : ℕ // 0 < a} → ℕ)
    (data : @ConeBulkCompletionData ℂ inferInstance laur.1 laur.2.1
      laur.2.2.1 laur.2.2.2.1 C inferInstance degC wt d) :
    ∃ σ : (degreewiseBulkCoordinateCompletion data.quotData : AlgCat ℂ) →ₐ[ℂ]
        (degreewiseBulkCoordinateCompletion data.quotData : AlgCat ℂ),
      @Continuous _ _ (degreewiseCompletionTopology data.quotData)
        (degreewiseCompletionTopology data.quotData) σ ∧
      (∀ f : laur.1, σ (laurentConeBulkScalar degA laur C degC wt d data f) =
        laurentConeBulkScalar degA laur C degC wt d data f) ∧
      (∀ c : C, σ ((laurentConeBulkGenerators degA laur C degC wt d data).2.2.1 c) =
        (laurentConeBulkGenerators degA laur C degC wt d data).2.2.1 c) ∧
      (∀ k : {k : ℕ // 0 < k},
        σ ((laurentConeBulkGenerators degA laur C degC wt d data).2.2.2 k) =
          (-1 : ℂ) ^ d k •
            (laurentConeBulkGenerators degA laur C degC wt d data).2.2.2 k) := by
  classical
  letI : CommRing laur.1 := laur.2.1
  letI : Algebra ℂ laur.1 := laur.2.2.1
  obtain ⟨fAlg, hfAlg_tmul, hfAlg_apply, hfAlg_gen⟩ :=
    coneBulkParityRawMap_general_exists ℂ laur.1 C d
  have hfAlg_lin : ∀ x, fAlg.toLinearMap x =
      LinearMap.lTensor _ (natBulkSuperParityMap ℂ d) x := hfAlg_apply
  have hf_grad_alg : ∀ w x, x ∈ data.grading w → fAlg.toLinearMap x ∈ data.grading w := by
    intro w x hx
    rw [hfAlg_lin x]
    exact coneBulkParityLTensor_preservesGrading_general ℂ laur.1 laur.2.2.2.1
      C degC wt d data w x hx
  have hf_J_alg : ∀ n x, x ∈ data.J n → fAlg.toLinearMap x ∈ data.J n := by
    intro n x hx
    let J := data.J
    let hJ_eq := data.J_eq
    change x ∈ (J n).restrictScalars ℂ at hx
    change fAlg.toLinearMap x ∈ (J n).restrictScalars ℂ
    rw [hfAlg_lin x]
    rw [hJ_eq n] at hx ⊢
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨s, m, b, rfl, hmb⟩
      rw [LinearMap.lTensor_tmul]
      exact Submodule.subset_span ⟨s, m, natBulkSuperParityMap ℂ d b, rfl,
        hmb.elim Or.inl (fun hb => Or.inr
          (natConeBulkSuperParityMap_preservesFiltration ℂ d n b hb))⟩
    · rw [map_zero]; exact Submodule.zero_mem _
    · intro u v _ _ hu hv; rw [map_add]; exact Submodule.add_mem _ hu hv
    · intro c u _ hu; rw [map_smul]; exact Submodule.smul_mem _ c hu
  have liftAlg : ∀ {R' : Type} [CommRing R'] {P : Type} [Ring P] [Algebra R' P]
      {G : ℤ → Submodule R' P} {K : ∀ w : ℤ, ℕ → Submodule R' (G w)} {J : ℕ → Ideal P}
      {alg_mem : ∀ a : R', algebraMap R' P a ∈ G 0}
      {hmul : ∀ a b (x : G a) (y : G b), (x : P) * (y : P) ∈ G (a + b)}
      (qdata' : QuotientComponentProductData G K J alg_mem hmul)
      (hK' : ∀ w n, K w n = ((J n).restrictScalars R').comap (G w).subtype)
      (f' : P →ₐ[R'] P)
      (hfG' : ∀ w x, x ∈ G w → f'.toLinearMap x ∈ G w)
      (hfJ' : ∀ n x, x ∈ J n → f'.toLinearMap x ∈ J n),
      ∃ σ : (degreewiseBulkCoordinateCompletion qdata' : AlgCat R') →ₐ[R']
          (degreewiseBulkCoordinateCompletion qdata' : AlgCat R'),
        @Continuous _ _ (degreewiseCompletionTopology qdata')
          (degreewiseCompletionTopology qdata') σ ∧
        (∀ x, σ (degreewiseCompletionCanonicalMap qdata' x) =
          degreewiseCompletionCanonicalMap qdata' (f' x)) := by
    intro R' _ P _ _ G K J alg_mem hmul qdata' hK' f' hfG' hfJ'
    let L := liftQuotientCompletionMap qdata' hK' f'.toLinearMap hfG' hfJ'
    have hmul := liftQuotientCompletionMap_map_mul qdata' hK' f' hfG' hfJ'
    have hscalar_unit := liftQuotientCompletionMap_scalar_unit qdata' hK' f' hfG' hfJ'
    let σ : (degreewiseBulkCoordinateCompletion qdata' : AlgCat R') →ₐ[R']
        (degreewiseBulkCoordinateCompletion qdata' : AlgCat R') :=
      AlgHom.ofLinearMap L hscalar_unit.2 hmul
    have hσ : ∀ y, σ y = L y := fun y => rfl
    have hcontL : @Continuous (degreewiseBulkCoordinateCompletion qdata')
        (degreewiseBulkCoordinateCompletion qdata') (degreewiseCompletionTopology qdata')
        (degreewiseCompletionTopology qdata') L :=
      liftQuotientCompletionMap_continuous qdata' hK' f'.toLinearMap hfG' hfJ'
    refine ⟨σ, hcontL, ?_⟩
    intro x
    rw [hσ]
    exact liftQuotientCompletionMap_extends qdata' hK' f'.toLinearMap hfG' hfJ' x
  obtain ⟨σ, hcontL, hextends⟩ := @liftAlg ℂ _
      (TensorProduct ℂ (TensorProduct ℂ laur.1 (AddMonoidAlgebra ℂ C))
        (NatBulkSuperPolynomialAlgebra ℂ d)) _ _
      data.grading (fun w n => ((data.J n).restrictScalars ℂ).comap (data.grading w).subtype)
      data.J data.alg_mem data.hmul
      data.quotData (fun _ _ => rfl) fAlg
    hf_grad_alg hf_J_alg
  refine ⟨σ, hcontL, ?_, ?_, ?_⟩
  · intro f
    rw [laurentConeBulkScalar_apply degA laur C degC wt d data f, hextends,
      hfAlg_tmul, map_one]
  · intro c
    rw [laurentConeBulkGenerators_curve degA laur C degC wt d data c, hextends,
      hfAlg_tmul, map_one]
  · intro k
    rw [laurentConeBulkGenerators_bulk degA laur C degC wt d data k, hextends,
      hfAlg_gen k, map_smul]

end HodgeAtoms

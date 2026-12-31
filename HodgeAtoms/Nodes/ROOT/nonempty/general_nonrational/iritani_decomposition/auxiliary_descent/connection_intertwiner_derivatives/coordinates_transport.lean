module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.laurent_quantum_modules.center_laurent_quantum_module.laurent_cone_bulk_actual
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.laurent_quantum_modules.center_laurent_quantum_module.laurent_cone_bulk_scalar
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.pairing_extension.required_data.degreewise_completion_topology.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.pairing_extension.required_data.degreewise_completion_canonical_map.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.laurent_quantum_modules.center_laurent_quantum_module.laurent_cone_bulk_generators.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.laurent_quantum_modules.center_laurent_quantum_module.laurent_cone_bulk_scalar.api

public section

open scoped TensorProduct

namespace HodgeAtoms

open BlowupCoefficientRings

set_option cleanup.letToHave false in
/-- An algebra carrying the Laurent cone-bulk coordinates is isomorphic, with its topology, to
the degreewise completion, and the isomorphism sends each coordinate and scalar to its
canonical image. -/
theorem laurentConeBulk_coordinates_equiv
    (degA : ℤ) (laur : LaurentGradedCompletionData ℂ 2 degA)
    (C : Type) [AddCommMonoid C] (degC : C →+ ℤ) (wt : C →+ ℝ)
    (d : {a : ℕ // 0 < a} → ℕ)
    (data : @ConeBulkCompletionData ℂ inferInstance laur.1 laur.2.1
      laur.2.2.1 laur.2.2.2.1 C inferInstance degC wt d)
    (X : AlgCat.{0} ℂ) (τ : TopologicalSpace X) (z a : X) (Q : C → X)
    (b : {k : ℕ // 0 < k} → X)
    (h : LaurentConeBulkCoordinatesOn degA laur C degC wt d data X τ z a Q b)
    (s : laur.1 → X) (hs : HEq s (laurentConeBulkScalar degA laur C degC wt d data)) :
    letI : CommRing laur.1 := laur.2.1
    letI : Algebra ℂ laur.1 := laur.2.2.1
    ∃ e : X ≃ₐ[ℂ] degreewiseBulkCoordinateCompletion data.quotData,
      @Continuous _ _ τ (degreewiseCompletionTopology data.quotData) e ∧
      @Continuous _ _ (degreewiseCompletionTopology data.quotData) τ e.symm ∧
      e z = degreewiseCompletionCanonicalMap data.quotData
        (((laur.2.2.2.2.1.2.1 (LaurentPolynomial.C Polynomial.X)) ⊗ₜ[ℂ]
          (1 : AddMonoidAlgebra ℂ C)) ⊗ₜ[ℂ] 1) ∧
      (∀ c, e (Q c) = degreewiseCompletionCanonicalMap data.quotData
        (((1 : laur.1) ⊗ₜ[ℂ] AddMonoidAlgebra.single c (1 : ℂ)) ⊗ₜ[ℂ] 1)) ∧
      (∀ k, e (b k) = degreewiseCompletionCanonicalMap data.quotData
        (((1 : laur.1) ⊗ₜ[ℂ] 1) ⊗ₜ[ℂ] natBulkGenerator ℂ d k)) ∧
      (∀ f : laur.1, e (s f) = degreewiseCompletionCanonicalMap data.quotData
        ((f ⊗ₜ[ℂ] (1 : AddMonoidAlgebra ℂ C)) ⊗ₜ[ℂ] 1)) := by
  letI : CommRing laur.1 := laur.2.1
  letI : Algebra ℂ laur.1 := laur.2.2.1
  obtain ⟨hAlg, hτ, hz, -, hQ, hb⟩ := h
  subst hAlg
  have hτ' := eq_of_heq hτ
  subst hτ'
  have hs' := eq_of_heq hs
  subst hs'
  letI : TopologicalSpace (degreewiseBulkCoordinateCompletion data.quotData) :=
    degreewiseCompletionTopology data.quotData
  refine ⟨AlgEquiv.refl, continuous_id, continuous_id, ?_, ?_, ?_, ?_⟩
  · exact (eq_of_heq hz).trans (laurentConeBulkGenerators_z_a degA laur C degC wt d data).1
  · intro c
    exact (congrFun (eq_of_heq hQ) c).trans
      (laurentConeBulkGenerators_curve degA laur C degC wt d data c)
  · intro k
    exact (congrFun (eq_of_heq hb) k).trans
      (laurentConeBulkGenerators_bulk degA laur C degC wt d data k)
  · intro f
    exact laurentConeBulkScalar_apply degA laur C degC wt d data f

end HodgeAtoms

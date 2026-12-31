module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.laurent_quantum_modules.center_laurent_quantum_module.laurent_cone_bulk_operators
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.laurent_quantum_modules.center_laurent_quantum_module.cone_bulk_raw_algebra_ext
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.cone_bulk_parity_raw_map_general
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.cone_bulk_super_parity_public.coneBulkSuperParityMap
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.laurent_quantum_modules.center_laurent_quantum_module.laurent_cone_bulk_scalar.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.laurent_quantum_modules.center_laurent_quantum_module.laurent_cone_bulk_generators.api

public section

open CategoryTheory
open scoped TensorProduct

namespace HodgeAtoms

open BlowupCoefficientRings

set_option cleanup.letToHave false in
/-- Raw parity compatibility for a continuous algebra map `σ` on the canonical degreewise
completion with the three parity actions: `σ` agrees on canonical images with the canonical
image of the raw parity algebra endomorphism, which is the tensor product of the identity with
the bulk parity linear map. -/
@[blueprint "laurent_cone_bulk_left_derivative_parity_compat"]
theorem laurentConeBulkLeftDerivativeParityCompat
    (degA : ℤ) (laur : LaurentGradedCompletionData ℂ 2 degA)
    (C : Type) [AddCommMonoid C] (degC : C →+ ℤ) (wt : C →+ ℝ)
    (d : {a : ℕ // 0 < a} → ℕ)
    (data : @ConeBulkCompletionData ℂ inferInstance laur.1 laur.2.1
      laur.2.2.1 laur.2.2.2.1 C inferInstance degC wt d)
    (σ : (degreewiseBulkCoordinateCompletion data.quotData : AlgCat ℂ) →ₐ[ℂ]
        (degreewiseBulkCoordinateCompletion data.quotData : AlgCat ℂ))
    (hσscalar : ∀ f : laur.1, σ (laurentConeBulkScalar degA laur C degC wt d data f) =
      laurentConeBulkScalar degA laur C degC wt d data f)
    (hσQ : ∀ c : C, σ ((laurentConeBulkGenerators degA laur C degC wt d data).2.2.1 c) =
      (laurentConeBulkGenerators degA laur C degC wt d data).2.2.1 c)
    (hσb : ∀ k : {k : ℕ // 0 < k},
      σ ((laurentConeBulkGenerators degA laur C degC wt d data).2.2.2 k) =
        (-1 : ℂ) ^ d k • (laurentConeBulkGenerators degA laur C degC wt d data).2.2.2 k) :
    letI : CommRing laur.1 := laur.2.1
    letI : Algebra ℂ laur.1 := laur.2.2.1
    ∃ π : (TensorProduct ℂ (TensorProduct ℂ laur.1 (AddMonoidAlgebra ℂ C))
        (NatBulkSuperPolynomialAlgebra ℂ d)) →ₐ[ℂ]
        (TensorProduct ℂ (TensorProduct ℂ laur.1 (AddMonoidAlgebra ℂ C))
          (NatBulkSuperPolynomialAlgebra ℂ d)),
      (∀ x, π x = TensorProduct.map LinearMap.id (natBulkSuperParityMap ℂ d) x) ∧
      (∀ x, σ (degreewiseCompletionCanonicalMap data.quotData x) =
        degreewiseCompletionCanonicalMap data.quotData (π x)) := by
  classical
  letI : CommRing laur.1 := laur.2.1
  letI : Algebra ℂ laur.1 := laur.2.2.1
  obtain ⟨π, hπ_tmul, hπ_apply, hπ_gen⟩ :=
    coneBulkParityRawMap_general_exists ℂ laur.1 C d
  have hmap_eq : ∀ (f : NatBulkSuperPolynomialAlgebra ℂ d →ₗ[ℂ]
        NatBulkSuperPolynomialAlgebra ℂ d)
      (y : TensorProduct ℂ (TensorProduct ℂ laur.1 (AddMonoidAlgebra ℂ C))
        (NatBulkSuperPolynomialAlgebra ℂ d)),
      TensorProduct.map LinearMap.id f y = LinearMap.lTensor _ f y :=
    fun f y => rfl
  have hπmap : ∀ x, π x =
      TensorProduct.map LinearMap.id (natBulkSuperParityMap ℂ d) x :=
    fun x => (hπ_apply x).trans (hmap_eq _ x).symm
  have hσπ : σ.comp (degreewiseCompletionCanonicalMap data.quotData) =
      (degreewiseCompletionCanonicalMap data.quotData).comp π := by
    refine @coneBulkRawAlgebraExt ℂ _ laur.1 laur.2.1 laur.2.2.1 C _ d
      (degreewiseBulkCoordinateCompletion data.quotData : AlgCat ℂ) _ _
      (σ.comp (degreewiseCompletionCanonicalMap data.quotData))
      ((degreewiseCompletionCanonicalMap data.quotData).comp π) ?_ ?_ ?_
    · intro s
      simp only [AlgHom.comp_apply]
      rw [← laurentConeBulkScalar_apply degA laur C degC wt d data s, hσscalar s,
        laurentConeBulkScalar_apply degA laur C degC wt d data s, hπ_tmul, map_one]
    · intro c
      simp only [AlgHom.comp_apply]
      rw [← laurentConeBulkGenerators_curve degA laur C degC wt d data c, hσQ c,
        laurentConeBulkGenerators_curve degA laur C degC wt d data c, hπ_tmul, map_one]
    · intro k
      simp only [AlgHom.comp_apply]
      rw [← laurentConeBulkGenerators_bulk degA laur C degC wt d data k, hσb k,
        laurentConeBulkGenerators_bulk degA laur C degC wt d data k, hπ_gen k, map_smul]
  refine ⟨π, hπmap, ?_⟩
  intro x
  rw [← AlgHom.comp_apply σ (degreewiseCompletionCanonicalMap data.quotData) x,
    ← AlgHom.comp_apply (degreewiseCompletionCanonicalMap data.quotData) π x,
    hσπ]

end HodgeAtoms

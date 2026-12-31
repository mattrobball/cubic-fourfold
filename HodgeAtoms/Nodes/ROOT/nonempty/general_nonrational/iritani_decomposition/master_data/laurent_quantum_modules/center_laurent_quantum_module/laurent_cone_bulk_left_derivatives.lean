module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.laurent_quantum_modules.center_laurent_quantum_module.laurent_cone_bulk_operators
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.cone_bulk_super_parity_public.coneBulkSuperParityMap
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.laurent_quantum_modules.center_laurent_quantum_module.laurent_cone_bulk_left_derivative_parity_compat
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.laurent_quantum_modules.center_laurent_quantum_module.laurent_cone_bulk_raw_left_derivative
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.laurent_quantum_modules.center_laurent_quantum_module.laurent_cone_bulk_left_derivative_grading_step
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.laurent_quantum_modules.center_laurent_quantum_module.laurent_cone_bulk_left_derivative_filtration_step
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.laurent_quantum_modules.center_laurent_quantum_module.degreewise_completion_shifted_twisted_family_lift
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.laurent_quantum_modules.center_laurent_quantum_module.laurent_cone_bulk_left_derivative_coordinates_transport
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.laurent_quantum_modules.center_laurent_quantum_module.laurent_cone_bulk_left_derivative_coordinates_abstract
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.laurent_quantum_modules.center_laurent_quantum_module.laurent_cone_bulk_left_derivatives_pack
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.laurent_quantum_modules.center_laurent_quantum_module.laurent_cone_bulk_generators.api

public section

open CategoryTheory
open scoped TensorProduct

namespace HodgeAtoms

open BlowupCoefficientRings

/-- Eliminate a lifted family using just the two raw coordinate rules and the
presentation of the generator and scalar maps. Work on an arbitrary target algebra
so that the coordinate calculation is independent of the completion. -/
private theorem useLiftedBulkDerivatives
    {S : Type} [CommRing S] [Algebra ℂ S]
    {C : Type} [AddCommMonoid C]
    {d : {a : ℕ // 0 < a} → ℕ}
    {U : AlgCat.{0} ℂ} [TopologicalSpace U]
    (ι : TensorProduct ℂ (TensorProduct ℂ S (AddMonoidAlgebra ℂ C))
        (NatBulkSuperPolynomialAlgebra ℂ d) →ₐ[ℂ] U)
    (σ : U →ₐ[ℂ] U)
    (z0 a0 : S)
    (g : U × U × (C → U) × ({k : ℕ // 0 < k} → U))
    (s0 : S → U)
    (hp : (g, s0) =
      ((ι ((z0 ⊗ₜ[ℂ] (1 : AddMonoidAlgebra ℂ C)) ⊗ₜ[ℂ] 1),
        ι ((a0 ⊗ₜ[ℂ] (1 : AddMonoidAlgebra ℂ C)) ⊗ₜ[ℂ] 1),
        fun c => ι (((1 : S) ⊗ₜ[ℂ] AddMonoidAlgebra.single c (1 : ℂ)) ⊗ₜ[ℂ] 1),
        fun k => ι (((1 : S) ⊗ₜ[ℂ] 1) ⊗ₜ[ℂ] natBulkGenerator ℂ d k)),
       fun f => ι ((f ⊗ₜ[ℂ] (1 : AddMonoidAlgebra ℂ C)) ⊗ₜ[ℂ] 1)))
    (D : {k : ℕ // 0 < k} →
        TensorProduct ℂ (TensorProduct ℂ S (AddMonoidAlgebra ℂ C))
          (NatBulkSuperPolynomialAlgebra ℂ d) →ₗ[ℂ]
        TensorProduct ℂ (TensorProduct ℂ S (AddMonoidAlgebra ℂ C))
          (NatBulkSuperPolynomialAlgebra ℂ d))
    (hkill : ∀ k (x : TensorProduct ℂ S (AddMonoidAlgebra ℂ C)),
      D k (x ⊗ₜ[ℂ] (1 : NatBulkSuperPolynomialAlgebra ℂ d)) = 0)
    (hgen : ∀ k l, D k (((1 : S) ⊗ₜ[ℂ] (1 : AddMonoidAlgebra ℂ C)) ⊗ₜ[ℂ]
        natBulkGenerator ℂ d l) = if k = l then 1 else 0)
    (hlift : ∃ L : {k : ℕ // 0 < k} → U →ₗ[ℂ] U, ∀ k,
      Continuous (L k) ∧ (∀ x, L k (ι x) = ι (D k x)) ∧
        ∀ f y, L k (f * y) = L k f * y + (if Odd (d k) then σ f else f) * L k y)
    {P : Prop}
    (pack : ∀ L : {k : ℕ // 0 < k} → U →ₗ[ℂ] U,
      (∀ k, Continuous (L k)) →
      (∀ k f y, L k (f * y) = L k f * y + (if Odd (d k) then σ f else f) * L k y) →
      ((∀ k, L k g.1 = 0) ∧ (∀ k, L k g.2.1 = 0) ∧
        (∀ k c, L k (g.2.2.1 c) = 0) ∧
        (∀ k l, L k (g.2.2.2 l) = if k = l then 1 else 0) ∧
        (∀ k f, L k (s0 f) = 0)) → P) : P := by
  obtain ⟨L, hL⟩ := hlift
  have ht := laurentConeBulkLeftDerivativeCoordinatesTransport ι D L
    (fun k => (hL k).2.1) hkill hgen
  exact pack L (fun k => (hL k).1) (fun k => (hL k).2.2)
    (laurentConeBulkLeftDerivativeCoordinatesAbstract ι L z0 a0 g s0 hp ht.1 ht.2)

set_option cleanup.letToHave false in
/-- The continuous left bulk derivatives on the canonical degreewise completion, constructed
from any continuous parity algebra map with the three parity actions: each derivative kills
`z`, `a`, every `Q^c` and every Laurent scalar, takes Kronecker values on the bulk generators,
and satisfies the product rule twisted by that parity map at odd indices. -/
@[blueprint "laurent_cone_bulk_left_derivatives"]
theorem laurentConeBulkLeftDerivatives_exists
    (degA : ℤ) (hdegA : degA < 0) (laur : LaurentGradedCompletionData ℂ 2 degA)
    (hlaur : laur = laurentGradedCompletion ℂ 2 (by decide) degA hdegA)
    (C : Type) [AddCommMonoid C] (degC : C →+ ℤ) (wt : C →+ ℝ) (hwt : ∀ c, 0 ≤ wt c)
    (d : {a : ℕ // 0 < a} → ℕ)
    (data : @ConeBulkCompletionData ℂ inferInstance laur.1 laur.2.1
      laur.2.2.1 laur.2.2.2.1 C inferInstance degC wt d)
    (hdata : data = @coneBulkGradedCompletion ℂ inferInstance
      laur.1 laur.2.1 laur.2.2.1 laur.2.2.2.1 laur.2.2.2.2.2.1
      laur.2.2.2.2.2.2.1 laur.2.2.2.2.2.2.2.2.1 C inferInstance degC wt hwt d)
    (σ : (degreewiseBulkCoordinateCompletion data.quotData : AlgCat ℂ) →ₐ[ℂ]
        (degreewiseBulkCoordinateCompletion data.quotData : AlgCat ℂ))
    (hσcont : @Continuous _ _ (degreewiseCompletionTopology data.quotData)
      (degreewiseCompletionTopology data.quotData) σ)
    (hσscalar : ∀ f : laur.1, σ (laurentConeBulkScalar degA laur C degC wt d data f) =
      laurentConeBulkScalar degA laur C degC wt d data f)
    (hσQ : ∀ c : C, σ ((laurentConeBulkGenerators degA laur C degC wt d data).2.2.1 c) =
      (laurentConeBulkGenerators degA laur C degC wt d data).2.2.1 c)
    (hσb : ∀ k : {k : ℕ // 0 < k},
      σ ((laurentConeBulkGenerators degA laur C degC wt d data).2.2.2 k) =
        (-1 : ℂ) ^ d k • (laurentConeBulkGenerators degA laur C degC wt d data).2.2.2 k) :
    ∃ bulkDerivative : {k : ℕ // 0 < k} →
        (degreewiseBulkCoordinateCompletion data.quotData : AlgCat ℂ) →ₗ[ℂ]
        (degreewiseBulkCoordinateCompletion data.quotData : AlgCat ℂ),
      (∀ k, @Continuous _ _ (degreewiseCompletionTopology data.quotData)
        (degreewiseCompletionTopology data.quotData) (bulkDerivative k)) ∧
      (∀ k f g, bulkDerivative k (f * g) =
        bulkDerivative k f * g + (if Odd (d k) then σ f else f) * bulkDerivative k g) ∧
      (∀ k, bulkDerivative k (laurentConeBulkGenerators degA laur C degC wt d data).1 = 0) ∧
      (∀ k, bulkDerivative k (laurentConeBulkGenerators degA laur C degC wt d data).2.1 = 0) ∧
      (∀ k c, bulkDerivative k
          ((laurentConeBulkGenerators degA laur C degC wt d data).2.2.1 c) = 0) ∧
      (∀ k l, bulkDerivative k
          ((laurentConeBulkGenerators degA laur C degC wt d data).2.2.2 l) =
        if k = l then 1 else 0) ∧
      (∀ k (f : laur.1), bulkDerivative k
          (laurentConeBulkScalar degA laur C degC wt d data f) = 0) := by
  classical
  letI : CommRing laur.1 := laur.2.1
  letI : Algebra ℂ laur.1 := laur.2.2.1
  letI : Ring (TensorProduct ℂ laur.1 (AddMonoidAlgebra ℂ C)) :=
    Algebra.TensorProduct.instRing
  letI : Algebra ℂ (TensorProduct ℂ laur.1 (AddMonoidAlgebra ℂ C)) :=
    Algebra.TensorProduct.instAlgebra
  letI : Ring (TensorProduct ℂ (TensorProduct ℂ laur.1 (AddMonoidAlgebra ℂ C))
      (NatBulkSuperPolynomialAlgebra ℂ d)) :=
    Algebra.TensorProduct.instRing
  letI : Algebra ℂ (TensorProduct ℂ (TensorProduct ℂ laur.1 (AddMonoidAlgebra ℂ C))
      (NatBulkSuperPolynomialAlgebra ℂ d)) :=
    Algebra.TensorProduct.instAlgebra
  refine (laurentConeBulkLeftDerivativeParityCompat degA laur C degC wt d data σ
      hσscalar hσQ hσb).elim ?_
  intro π hp
  refine (laurentConeBulkRawLeftDerivative_exists laur.1 C d).elim ?_
  intro D hd
  have hgrade :=
    laurentConeBulkLeftDerivativeGrading_step laur.1 laur.2.2.2.1 C degC wt d data D
      hd.1 hd.2.1 hd.2.2
  have hfilt :=
    laurentConeBulkLeftDerivativeFiltration_step laur.1 laur.2.2.2.1 C degC wt d data D
      hd.1 hd.2.1 hd.2.2
  have hlift := by
    with_reducible_and_instances
      exact degreewiseCompletion_shiftedTwistedFamily_exists data.quotData
        (fun k => Odd (d k)) D (fun k => (d k : ℤ) - 2) (fun k => k.val)
        hgrade hfilt
        (fun x => TensorProduct.map LinearMap.id (natBulkSuperParityMap ℂ d) x)
        σ hσcont
        (fun x => (hp.2 x).trans
          (congrArg (degreewiseCompletionCanonicalMap data.quotData) (hp.1 x)))
        (fun i x y => hd.2.2 i x y)
  have hpair := laurentConeBulkGenerators_scalar_pair degA laur C degC wt d data
  have transfer := by
    with_reducible_and_instances
      exact @useLiftedBulkDerivatives laur.1 laur.2.1 laur.2.2.1 C inferInstance d
        (degreewiseBulkCoordinateCompletion data.quotData : AlgCat ℂ)
        (degreewiseCompletionTopology data.quotData)
        (degreewiseCompletionCanonicalMap data.quotData) σ
        (laur.2.2.2.2.1.2.1 (LaurentPolynomial.C Polynomial.X))
        (laur.2.2.2.2.1.2.1 (LaurentPolynomial.T 1))
        (laurentConeBulkGenerators degA laur C degC wt d data)
        (laurentConeBulkScalar degA laur C degC wt d data) hpair
  have pack := laurentConeBulkLeftDerivatives_pack degA laur C degC wt d data σ
  with_reducible_and_instances
    exact transfer D hd.2.1 hd.1 hlift pack

end HodgeAtoms

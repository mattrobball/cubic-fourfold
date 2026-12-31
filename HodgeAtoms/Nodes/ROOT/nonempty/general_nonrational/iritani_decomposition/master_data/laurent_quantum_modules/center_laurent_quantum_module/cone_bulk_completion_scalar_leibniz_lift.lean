module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Basic.Complex.Basic
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_bulk_coefficient_public.coneBulkCoefficient
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.pairing_extension.required_data.degreewise_completion_canonical_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.pairing_extension.required_data.degreewise_completion_topology
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.pairing_extension.required_data.nat_bulk_generator
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_similarity.euler_intertwining.child1.cone_bulk_z_coefficient_extract.raw_scalar_shift
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.quotient_completion_lift_spec
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.laurent_quantum_modules.center_laurent_quantum_module.tensor_map_id_leibniz
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.laurent_quantum_modules.center_laurent_quantum_module.tensor_map_id_outer_leibniz

public section

open scoped TensorProduct

namespace HodgeAtoms

open BlowupCoefficientRings

/-- Degree-preserving Leibniz lift to the cone-bulk degreewise completion: a
complex-linear Leibniz map `δ` on the scalar algebra `K`, preserving every
grading piece, extends along `δ ⊗ id ⊗ id` to a continuous complex-linear
Leibniz map on the completion that agrees with the raw tensor map on every
canonical image. Only a ring structure is required on the bulk factor. -/
@[blueprint "cone_bulk_completion_scalar_leibniz_lift"]
theorem coneBulkCompletionScalarLeibnizLift_exists
    {K : Type} [CommRing K] [Algebra ℂ K] {GS : ℤ → Submodule ℂ K}
    {C : Type} [AddCommMonoid C] {degC : C →+ ℤ} {wt : C →+ ℝ}
    {d : {a : ℕ // 0 < a} → ℕ}
    (data : ConeBulkCompletionData ℂ K GS C degC wt d)
    (δ : K →ₗ[ℂ] K)
    (hδgrad : ∀ (w : ℤ) (s : K), s ∈ GS w → δ s ∈ GS w)
    (hδleib : ∀ f g : K, δ (f * g) = δ f * g + f * δ g) :
    ∃ Z : (degreewiseBulkCoordinateCompletion data.quotData : AlgCat ℂ) →ₗ[ℂ]
          (degreewiseBulkCoordinateCompletion data.quotData : AlgCat ℂ),
      @Continuous _ _ (degreewiseCompletionTopology data.quotData)
          (degreewiseCompletionTopology data.quotData) Z ∧
      (∀ f g, Z (f * g) = Z f * g + f * Z g) ∧
      (∀ x, Z (degreewiseCompletionCanonicalMap data.quotData x) =
        degreewiseCompletionCanonicalMap data.quotData
          (TensorProduct.map (TensorProduct.map δ LinearMap.id) LinearMap.id x)) := by
  let raw :=
    TensorProduct.map (TensorProduct.map δ (LinearMap.id : AddMonoidAlgebra ℂ C →ₗ[ℂ]
      AddMonoidAlgebra ℂ C))
      (LinearMap.id : NatBulkSuperPolynomialAlgebra ℂ d →ₗ[ℂ] NatBulkSuperPolynomialAlgebra ℂ d)
  have hrawShift :=
    coneBulkRaw_scalarShift data δ 0 fun w s hs => by
      simpa using hδgrad w s hs
  have hraw_grad : ∀ w x, x ∈ data.grading w → raw x ∈ data.grading w := by
    intro w x hx
    have hx' := hrawShift.1 w x hx
    rw [add_zero] at hx'
    exact hx'
  have hraw_J : ∀ n x, x ∈ data.J n → raw x ∈ data.J n :=
    fun n x hx => hrawShift.2 n x hx
  have hinner :
      ∀ x y : K ⊗[ℂ] AddMonoidAlgebra ℂ C,
        TensorProduct.map δ (LinearMap.id : AddMonoidAlgebra ℂ C →ₗ[ℂ] AddMonoidAlgebra ℂ C)
            (x * y) =
          TensorProduct.map δ (LinearMap.id : AddMonoidAlgebra ℂ C →ₗ[ℂ] AddMonoidAlgebra ℂ C) x *
              y +
            x *
              TensorProduct.map δ
                (LinearMap.id : AddMonoidAlgebra ℂ C →ₗ[ℂ] AddMonoidAlgebra ℂ C) y :=
    fun x y => tensorMapId_leibniz δ hδleib x y
  have hraw_leib :
      ∀ x y : (K ⊗[ℂ] AddMonoidAlgebra ℂ C) ⊗[ℂ] NatBulkSuperPolynomialAlgebra ℂ d,
        raw (x * y) = raw x * y + x * raw y :=
    fun x y =>
      tensorMapIdOuter_leibniz
        (TensorProduct.map δ (LinearMap.id : AddMonoidAlgebra ℂ C →ₗ[ℂ] AddMonoidAlgebra ℂ C))
        hinner x y
  have hLift :
      ∀ {P : Type} [Ring P] [Algebra ℂ P]
        {G : ℤ → Submodule ℂ P}
        {Ker : ∀ w : ℤ, ℕ → Submodule ℂ (G w)} {J : ℕ → Ideal P}
        {alg_mem : ∀ a : ℂ, algebraMap ℂ P a ∈ G 0}
        {hmul : ∀ a b (x : G a) (y : G b), (x : P) * (y : P) ∈ G (a + b)}
        (q : QuotientComponentProductData G Ker J alg_mem hmul)
        (f : P →ₗ[ℂ] P)
        (_hf_grad : ∀ w x, x ∈ G w → f x ∈ G w)
        (_hf_J : ∀ n x, x ∈ J n → f x ∈ J n)
        (_hf_mul : ∀ x y : P, f (x * y) = f x * y + x * f y),
        ∃ Z : degreewiseBulkCoordinateCompletion q →ₗ[ℂ]
            degreewiseBulkCoordinateCompletion q,
          @Continuous _ _ (degreewiseCompletionTopology q)
            (degreewiseCompletionTopology q) Z ∧
          (∀ x y, Z (x * y) = Z x * y + x * Z y) ∧
          (∀ x, Z (degreewiseCompletionCanonicalMap q x) =
            degreewiseCompletionCanonicalMap q (f x)) := by
    intro P _ _ G Ker J alg_mem hmul q f hf_grad hf_J hf_mul
    obtain ⟨Z, hZcont, -, hZleib_im, hZext⟩ :=
      liftQuotientCompletionMap_spec q f hf_grad hf_J
    exact ⟨Z, hZcont, hZleib_im hf_mul, hZext⟩
  with_reducible_and_instances
    exact hLift data.quotData raw hraw_grad hraw_J hraw_leib

end HodgeAtoms

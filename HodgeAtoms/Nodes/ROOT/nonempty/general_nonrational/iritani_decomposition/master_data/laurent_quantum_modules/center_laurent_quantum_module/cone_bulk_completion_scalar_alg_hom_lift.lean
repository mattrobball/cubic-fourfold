module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Basic.Complex.Basic
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_bulk_coefficient_public.coneBulkCoefficient
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.pairing_extension.required_data.degreewise_completion_canonical_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.pairing_extension.required_data.degreewise_completion_topology
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.pairing_extension.required_data.nat_bulk_generator
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_similarity.euler_intertwining.child1.cone_bulk_z_coefficient_extract.raw_scalar_shift
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.quotient_completion_lift_continuous
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.quotient_completion_lift_extends
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.quotient_completion_lift_map_mul
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.quotient_completion_lift_scalar_unit
import TauCeti.Algebra.TensorProduct.MapLinear

public section

open scoped TensorProduct

namespace HodgeAtoms

open BlowupCoefficientRings

set_option cleanup.letToHave false in
/-- Degree-preserving algebra lift to the cone-bulk degreewise completion: a grading-preserving
complex algebra endomorphism `φ` of the scalar algebra `K` extends along
`φ ⊗ id ⊗ id` to a continuous complex algebra endomorphism of the completion that agrees
with the raw tensor map on every canonical image. The raw algebra endomorphism is the nested
`Algebra.TensorProduct.map` of `φ` with identity algebra maps. -/
@[blueprint "cone_bulk_completion_scalar_alg_hom_lift"]
theorem coneBulkCompletionScalarAlgHomLift_exists
    {K : Type} [CommRing K] [Algebra ℂ K] {GS : ℤ → Submodule ℂ K}
    {C : Type} [AddCommMonoid C] {degC : C →+ ℤ} {wt : C →+ ℝ}
    {d : {a : ℕ // 0 < a} → ℕ}
    (data : ConeBulkCompletionData ℂ K GS C degC wt d)
    (φ : K →ₐ[ℂ] K)
    (hφgrad : ∀ (w : ℤ) (s : K), s ∈ GS w → φ s ∈ GS w) :
    ∃ F : (degreewiseBulkCoordinateCompletion data.quotData : AlgCat ℂ) →ₐ[ℂ]
          (degreewiseBulkCoordinateCompletion data.quotData : AlgCat ℂ),
      @Continuous _ _ (degreewiseCompletionTopology data.quotData)
          (degreewiseCompletionTopology data.quotData) F ∧
      (∀ x, F (degreewiseCompletionCanonicalMap data.quotData x) =
        degreewiseCompletionCanonicalMap data.quotData
          (TensorProduct.map (TensorProduct.map φ.toLinearMap LinearMap.id) LinearMap.id x)) := by
  let Falg : TensorProduct ℂ (TensorProduct ℂ K (AddMonoidAlgebra ℂ C))
        (NatBulkSuperPolynomialAlgebra ℂ d) →ₐ[ℂ]
      TensorProduct ℂ (TensorProduct ℂ K (AddMonoidAlgebra ℂ C))
        (NatBulkSuperPolynomialAlgebra ℂ d) :=
    Algebra.TensorProduct.map
      (Algebra.TensorProduct.map φ (AlgHom.id ℂ (AddMonoidAlgebra ℂ C)))
      (AlgHom.id ℂ (NatBulkSuperPolynomialAlgebra ℂ d))
  have hinner : ∀ y, (Algebra.TensorProduct.map φ
        (AlgHom.id ℂ (AddMonoidAlgebra ℂ C))).toLinearMap y =
      TensorProduct.map φ.toLinearMap LinearMap.id y := by
    intro y
    have happly : (Algebra.TensorProduct.map φ
          (AlgHom.id ℂ (AddMonoidAlgebra ℂ C))).toLinearMap y =
        (Algebra.TensorProduct.map φ (AlgHom.id ℂ (AddMonoidAlgebra ℂ C))) y := rfl
    rw [happly, Algebra.TensorProduct.map_apply_eq_map, AlgHom.toLinearMap_id]
  have hlin : ∀ x, Falg.toLinearMap x =
      TensorProduct.map (TensorProduct.map φ.toLinearMap LinearMap.id) LinearMap.id x := by
    intro x
    have happly : ∀ z, Falg.toLinearMap z = Falg z := fun z => rfl
    rw [happly x, Algebra.TensorProduct.map_apply_eq_map, AlgHom.toLinearMap_id,
      show (Algebra.TensorProduct.map φ
          (AlgHom.id ℂ (AddMonoidAlgebra ℂ C))).toLinearMap =
        TensorProduct.map φ.toLinearMap LinearMap.id from LinearMap.ext hinner]
  have hraw := coneBulkRaw_scalarShift data φ.toLinearMap 0
    (fun w s hs => by simpa using hφgrad w s hs)
  have hgrad : ∀ w x, x ∈ data.grading w → Falg.toLinearMap x ∈ data.grading w := by
    intro w x hx
    rw [hlin x]
    simpa using hraw.1 w x hx
  have hJ : ∀ n x, x ∈ data.J n → Falg.toLinearMap x ∈ data.J n := by
    intro n x hx
    rw [hlin x]
    exact hraw.2 n x hx
  have liftAlg : ∀ {R' : Type} [CommRing R'] {P : Type} [Ring P] [Algebra R' P]
      {G : ℤ → Submodule R' P} {K' : ∀ w : ℤ, ℕ → Submodule R' (G w)} {J : ℕ → Ideal P}
      {alg_mem : ∀ a : R', algebraMap R' P a ∈ G 0}
      {hmul : ∀ a b (x : G a) (y : G b), (x : P) * (y : P) ∈ G (a + b)}
      (qdata' : QuotientComponentProductData G K' J alg_mem hmul)
      (hK' : ∀ w n, K' w n = ((J n).restrictScalars R').comap (G w).subtype)
      (f' : P →ₐ[R'] P)
      (hfG' : ∀ w x, x ∈ G w → f'.toLinearMap x ∈ G w)
      (hfJ' : ∀ n x, x ∈ J n → f'.toLinearMap x ∈ J n),
      ∃ σ : (degreewiseBulkCoordinateCompletion qdata' : AlgCat R') →ₐ[R']
          (degreewiseBulkCoordinateCompletion qdata' : AlgCat R'),
        @Continuous _ _ (degreewiseCompletionTopology qdata')
          (degreewiseCompletionTopology qdata') σ ∧
        (∀ x, σ (degreewiseCompletionCanonicalMap qdata' x) =
          degreewiseCompletionCanonicalMap qdata' (f' x)) := by
    intro R' _ P _ _ G K' J alg_mem hmul qdata' hK' f' hfG' hfJ'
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
  have hlinA : ∀ x, Falg x =
      TensorProduct.map (TensorProduct.map φ.toLinearMap LinearMap.id) LinearMap.id x := hlin
  with_reducible_and_instances
    obtain ⟨F, hFcont, hFext⟩ := @liftAlg ℂ _
      (TensorProduct ℂ (TensorProduct ℂ K (AddMonoidAlgebra ℂ C))
        (NatBulkSuperPolynomialAlgebra ℂ d)) _ _
      data.grading (fun w n => ((data.J n).restrictScalars ℂ).comap (data.grading w).subtype)
      data.J data.alg_mem data.hmul
      data.quotData (fun _ _ => rfl) Falg
      hgrad hJ
  refine ⟨F, hFcont, fun x => ?_⟩
  rw [hFext x, hlinA x]

end HodgeAtoms

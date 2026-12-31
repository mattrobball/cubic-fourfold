module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.finite_cone_bulk_completion
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.target_completion_public.coneBulkCompletedAlgebra

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_bulk_coefficient.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_tensor_coefficient.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_similarity.euler_intertwining.child1.cone_bulk_z_coefficient_ext.level_lift_sum_rep
import HodgeAtoms.Nodes.«def».qrr_admissible_completion.degreewise_level_alg_hom

public noncomputable section

open scoped TensorProduct DirectSum
namespace HodgeAtoms.BlowupCoefficientRings

local notation "Idx[" d "]" => (({a // Even (d a)} →₀ ℕ) × Finset {a // Odd (d a)})
local notation "Raw[" R "," S "," M "," d "]" =>
  ((S ⊗[R] AddMonoidAlgebra R M) ⊗[R]
    (MvPolynomial {a // Even (d a)} R ⊗[R] ExteriorAlgebra R ({a // Odd (d a)} →₀ R)))

/-- Supported completed elements have supported polynomial approximations at a fixed level. -/
@[blueprint "finite_cone_bulk_support_approx"]
theorem finiteConeBulkSupportApprox
    {R S M : Type} [CommRing R] [CommRing S] [Algebra R S] [AddCommMonoid M]
    {GS : ℤ → Submodule R S} {degM : M →+ ℤ} {wt : M →+ ℝ}
    {d : {a : ℕ // 0 < a} → ℕ}
    (data : ConeBulkCompletionData R S GS M degM wt d)
    (coords : Finset {a : ℕ // 0 < a}) (z : coneBulkCompletedAlgebra data)
    (hz : z ∈ finiteConeBulkCompletion data coords) (N : ℕ) :
    ∃ p : Raw[R,S,M,d],
      (∀ (β : M) (ν : Idx[d]), ((∃ a ∈ ν.1.support, a.val ∉ coords) ∨ (∃ a ∈ ν.2, a.val ∉ coords)) → coneTensorCoefficient (R := R) (S := S) d β ν p = 0) ∧
      (∀ (β : M) (ν : Idx[d]), coneBulkCoefficientLevel wt β ν ≤ N + 2 →
        coneTensorCoefficient (R := R) (S := S) d β ν p = coneBulkCoefficient data β ν z) := by
  classical
  let Good : Idx[d] → Prop := fun ν =>
    ¬ ((∃ a ∈ ν.1.support, a.val ∉ coords) ∨ (∃ a ∈ ν.2, a.val ∉ coords))
  let B := (MvPolynomial.basisMonomials {a // Even (d a)} R).tensorProduct
    (Finsupp.basisSingleOne (R := R) (ι := {a // Odd (d a)})).ExteriorAlgebra
  let filt : (Idx[d] →₀ R) →ₗ[R] (Idx[d] →₀ R) := {
    toFun := fun f => f.filter Good
    map_add' := by intros; exact Finsupp.filter_add
    map_smul' := by intros; exact Finsupp.filter_smul }
  let proj := B.repr.symm.toLinearMap.comp (filt.comp B.repr.toLinearMap)
  let rawProj : Raw[R,S,M,d] →ₗ[R] Raw[R,S,M,d] :=
    TensorProduct.map LinearMap.id proj
  have hproj : ∀ (r : Raw[R,S,M,d]) (β : M) (ν : Idx[d]),
      coneTensorCoefficient (R := R) (S := S) d β ν (rawProj r) =
        if Good ν then coneTensorCoefficient (R := R) (S := S) d β ν r else 0 := by
    intro x β ν
    have hb : ∀ b, B.repr (proj b) ν = if Good ν then B.repr b ν else 0 := by
      intro b
      simp [proj, filt, Finsupp.filter_apply]
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul x b =>
      induction x using TensorProduct.induction_on with
      | zero => simp
      | tmul s m =>
        simp only [rawProj, TensorProduct.map_tmul, LinearMap.id_coe, id_eq]
        rw [coneTensorCoefficient_tmul, coneTensorCoefficient_tmul]
        change B.repr (proj b) ν • (m.coeff β • s) = _
        rw [hb]
        split_ifs <;> first | rfl | simp only [zero_smul]
      | add x y hx hy =>
        simp only [TensorProduct.add_tmul, map_add, hx, hy]
        split_ifs <;> simp
    | add x y hx hy =>
      simp only [map_add, hx, hy]
      split_ifs <;> simp
  choose r hr using (fun (i : ℤ) => degreewiseCompletion_exists_rep data.quotData (N + 2) i
    (degreewiseCompletionComponent data.quotData z i))
  let raw : Raw[R,S,M,d] := ∑ i ∈ (show ⨁ j : ℤ, ↥((data.quotData.quotientTower j).lim) from z).support,
    (r i : Raw[R,S,M,d])
  have hraw : ∀ (β : M) (ν : Idx[d]), coneBulkCoefficientLevel wt β ν ≤ N + 2 →
      coneBulkCoefficient data β ν z = coneTensorCoefficient (R := R) (S := S) d β ν raw := by
    intro β ν hν
    rw [coneBulkCoefficient_eq_levelLift]
    exact degreewiseCompletionLevelLift_eq_sum_rep data.quotData z r hr hν
      (coneTensorCoefficient (R := R) (S := S) d β ν)
      (coneTensorCoefficient_eq_zero_of_mem data β ν)
  refine ⟨rawProj raw, ?_, ?_⟩
  · intro β ν hν
    rw [hproj]
    have hg : ¬ Good ν := fun h => h hν
    simp [hg]
  · intro β ν hν
    rw [hproj]
    by_cases hg : Good ν
    · simpa [hg] using (hraw β ν hν).symm
    · have hzν : coneBulkCoefficient data β ν z = 0 :=
        (mem_finiteConeBulkCompletion data coords z).mp hz β ν (by by_contra h; exact hg h)
      simp [hg, hzν]

end HodgeAtoms.BlowupCoefficientRings

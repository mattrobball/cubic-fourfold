module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.finite_cone_bulk_completion
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.target_completion_public.coneBulkCompletedAlgebra

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_tensor_coefficient.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.bulk_basis_mul
import TauCeti.Algebra.MonoidAlgebra.Basis

public noncomputable section

open scoped TensorProduct
namespace HodgeAtoms.BlowupCoefficientRings

local notation "Idx[" d "]" => (({a // Even (d a)} →₀ ℕ) × Finset {a // Odd (d a)})
local notation "Raw[" R "," S "," M "," d "]" =>
  ((S ⊗[R] AddMonoidAlgebra R M) ⊗[R]
    (MvPolynomial {a // Even (d a)} R ⊗[R] ExteriorAlgebra R ({a // Odd (d a)} →₀ R)))

/-- Raw cone-bulk polynomials supported on selected coordinates are closed under products. -/
@[blueprint "finite_cone_bulk_raw_support_mul"]
theorem finiteConeBulkRawSupportMul
    {R S M : Type} [CommRing R] [CommRing S] [Algebra R S] [AddCommMonoid M]
    {d : {a : ℕ // 0 < a} → ℕ}
    (coords : Finset {a : ℕ // 0 < a}) (p q : Raw[R,S,M,d])
    (hp : ∀ (β : M) (ν : Idx[d]), ((∃ a ∈ ν.1.support, a.val ∉ coords) ∨ (∃ a ∈ ν.2, a.val ∉ coords)) → coneTensorCoefficient (R := R) (S := S) d β ν p = 0)
    (hq : ∀ (β : M) (ν : Idx[d]), ((∃ a ∈ ν.1.support, a.val ∉ coords) ∨ (∃ a ∈ ν.2, a.val ∉ coords)) → coneTensorCoefficient (R := R) (S := S) d β ν q = 0) :
    ∀ (β : M) (ν : Idx[d]), ((∃ a ∈ ν.1.support, a.val ∉ coords) ∨ (∃ a ∈ ν.2, a.val ∉ coords)) → coneTensorCoefficient (R := R) (S := S) d β ν (p * q) = 0 := by
  classical
  letI : Ring (Raw[R,S,M,d]) := Algebra.TensorProduct.instRing
  let B := (MvPolynomial.basisMonomials {a // Even (d a)} R).tensorProduct
    (Finsupp.basisSingleOne (R := R) (ι := {a // Odd (d a)})).ExteriorAlgebra
  let C := (AddMonoidAlgebra.basis M R).tensorProduct B
  let F := (TensorProduct.assoc R S (AddMonoidAlgebra R M) _).trans
    (TensorProduct.equivFinsuppOfBasisRight C)
  have hcoord : ∀ (x : Raw[R,S,M,d]) (β : M) (ν : Idx[d]),
      F x (β, ν) = coneTensorCoefficient (R := R) (S := S) d β ν x := by
    intro x β ν
    induction x using TensorProduct.induction_on with
    | zero => simp [F]
    | add x y hx hy => simp only [map_add, Finsupp.add_apply, hx, hy]
    | tmul x z =>
      induction x using TensorProduct.induction_on with
      | zero => simp [F]
      | add x y hx hy => simp only [TensorProduct.add_tmul, map_add, Finsupp.add_apply, hx, hy]
      | tmul s m =>
        simp [F, C, TensorProduct.assoc_tmul,
          TensorProduct.equivFinsuppOfBasisRight_apply_tmul_apply,
          coneTensorCoefficient_tmul, Module.Basis.tensorProduct_repr_tmul_apply,
          AddMonoidAlgebra.basis_repr, smul_smul, mul_comm, B]
  have hexp : ∀ x : Raw[R,S,M,d],
      x = ∑ i ∈ (F x).support,
        ((F x i ⊗ₜ[R] AddMonoidAlgebra.single i.1 (1 : R)) ⊗ₜ[R] B i.2) := by
    intro x
    calc
      x = (TensorProduct.assoc R S (AddMonoidAlgebra R M) _).symm
            ((TensorProduct.equivFinsuppOfBasisRight C).symm (F x)) := by simp [F]
      _ = _ := by
        simp only [TensorProduct.equivFinsuppOfBasisRight_symm_apply, Finsupp.sum,
          map_sum, C, Module.Basis.tensorProduct_apply', AddMonoidAlgebra.basis_apply,
          TensorProduct.assoc_symm_tmul]
  have hterm : ∀ (β : M) (ν m n : Idx[d]) (b c : M) (s t : S),
      (∀ a ∈ m.1.support, a.val ∈ coords) → (∀ a ∈ m.2, a.val ∈ coords) →
      (∀ a ∈ n.1.support, a.val ∈ coords) → (∀ a ∈ n.2, a.val ∈ coords) →
      ((∃ a ∈ ν.1.support, a.val ∉ coords) ∨ (∃ a ∈ ν.2, a.val ∉ coords)) →
      coneTensorCoefficient (R := R) (S := S) d β ν
        (((s ⊗ₜ[R] AddMonoidAlgebra.single b (1 : R)) ⊗ₜ[R] B m) *
         ((t ⊗ₜ[R] AddMonoidAlgebra.single c (1 : R)) ⊗ₜ[R] B n)) = 0 := by
    intro β ν m n b c s t hm₁ hm₂ hn₁ hn₂ hν
    have hgood : (∀ a ∈ (m.1 + n.1).support, a.val ∈ coords) ∧
        (∀ a ∈ m.2 ∪ n.2, a.val ∈ coords) := by
      constructor
      · intro a ha
        rcases Finset.mem_union.mp (Finsupp.support_add ha) with ha | ha
        · exact hm₁ a ha
        · exact hn₁ a ha
      · intro a ha
        rcases Finset.mem_union.mp ha with ha | ha
        · exact hm₂ a ha
        · exact hn₂ a ha
    have hne : ν ≠ (m.1 + n.1, m.2 ∪ n.2) := by
      intro heq
      subst ν
      rcases hν with ⟨a, ha, hout⟩ | ⟨a, ha, hout⟩
      · exact hout (hgood.1 a ha)
      · exact hout (hgood.2 a ha)
    by_cases hd : Disjoint m.2 n.2
    · obtain ⟨u, hu⟩ := bulkBasisMulDisjoint R d m n hd
      change B m * B n = u • B (m.1 + n.1, m.2 ∪ n.2) at hu
      have hr : B.repr (u • B (m.1 + n.1, m.2 ∪ n.2)) ν = 0 := by
        rw [Units.smul_def, map_zsmul, Finsupp.smul_apply, B.repr_self,
          Finsupp.single_eq_of_ne hne, smul_zero]
      rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, hu,
        coneTensorCoefficient_tmul]
      change B.repr (u • B (m.1 + n.1, m.2 ∪ n.2)) ν • _ = 0
      rw [hr, zero_smul]
    · have hu := bulkBasisMulNondisjoint R d m n hd
      change B m * B n = 0 at hu
      simp only [Algebra.TensorProduct.tmul_mul_tmul, hu, TensorProduct.tmul_zero, map_zero]
  intro β ν hν
  have heq : p * q =
      (∑ i ∈ (F p).support, ((F p i ⊗ₜ[R] AddMonoidAlgebra.single i.1 (1 : R)) ⊗ₜ[R] B i.2)) *
      (∑ j ∈ (F q).support, ((F q j ⊗ₜ[R] AddMonoidAlgebra.single j.1 (1 : R)) ⊗ₜ[R] B j.2)) :=
    congrArg₂ (· * ·) (hexp p) (hexp q)
  let P : M × Idx[d] → Raw[R,S,M,d] := fun i =>
    (F p i ⊗ₜ[R] AddMonoidAlgebra.single i.1 (1 : R)) ⊗ₜ[R] B i.2
  let Q : M × Idx[d] → Raw[R,S,M,d] := fun j =>
    (F q j ⊗ₜ[R] AddMonoidAlgebra.single j.1 (1 : R)) ⊗ₜ[R] B j.2
  have hprod : (∑ i ∈ (F p).support, P i) * (∑ j ∈ (F q).support, Q j) =
      ∑ i ∈ (F p).support, ∑ j ∈ (F q).support, P i * Q j := by
    have h1 : (∑ i ∈ (F p).support, P i) * (∑ j ∈ (F q).support, Q j) =
        ∑ i ∈ (F p).support, P i * (∑ j ∈ (F q).support, Q j) := by
      exact Finset.sum_mul _ _ _
    rw [h1]
    apply Finset.sum_congr rfl
    intro i hi
    exact Finset.mul_sum _ _ _
  change p * q = (∑ i ∈ (F p).support, P i) * (∑ j ∈ (F q).support, Q j) at heq
  rw [heq, hprod, map_sum]
  simp only [map_sum]
  apply Finset.sum_eq_zero
  intro i hi
  apply Finset.sum_eq_zero
  intro j hj
  have hpi : (F p) i ≠ 0 := Finsupp.mem_support_iff.mp hi
  have hqj : (F q) j ≠ 0 := Finsupp.mem_support_iff.mp hj
  have hmi : ∀ a ∈ i.2.1.support, a.val ∈ coords := by
    intro a ha
    by_contra hn
    exact hpi ((hcoord p i.1 i.2).trans (hp i.1 i.2 (Or.inl ⟨a, ha, hn⟩)))
  have hni : ∀ a ∈ i.2.2, a.val ∈ coords := by
    intro a ha
    by_contra hn
    exact hpi ((hcoord p i.1 i.2).trans (hp i.1 i.2 (Or.inr ⟨a, ha, hn⟩)))
  have hmj : ∀ a ∈ j.2.1.support, a.val ∈ coords := by
    intro a ha
    by_contra hn
    exact hqj ((hcoord q j.1 j.2).trans (hq j.1 j.2 (Or.inl ⟨a, ha, hn⟩)))
  have hnj : ∀ a ∈ j.2.2, a.val ∈ coords := by
    intro a ha
    by_contra hn
    exact hqj ((hcoord q j.1 j.2).trans (hq j.1 j.2 (Or.inr ⟨a, ha, hn⟩)))
  exact hterm β ν i.2 j.2 i.1 j.1 ((F p) i) ((F q) j) hmi hni hmj hnj hν

end HodgeAtoms.BlowupCoefficientRings

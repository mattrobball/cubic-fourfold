module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.pairing_extension.required_data.nat_bulk_generator
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_bulk_zero_restriction_public.coneBulkConstantTerm
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_tensor_coefficient

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.pairing_extension.required_data.nat_bulk_generator.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_bulk_zero_restriction
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_tensor_coefficient.api
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.LinearAlgebra.ExteriorAlgebra.Basic
import Mathlib.RingTheory.TensorProduct.Basic
import TauCeti.LinearAlgebra.ExteriorAlgebra.AlgebraMapInv
import TauCeti.RingTheory.MvPolynomial.Basic

public section

open scoped Classical TensorProduct

namespace HodgeAtoms

open BlowupCoefficientRings

local notation "EvenIdx[" d "]" => {a : {n : ℕ // 0 < n} // Even (d a)}
local notation "OddIdx[" d "]" => {a : {n : ℕ // 0 < n} // Odd (d a)}
local notation "BulkPoly[" d "]" =>
  (MvPolynomial EvenIdx[d] ℂ ⊗[ℂ] ExteriorAlgebra ℂ (OddIdx[d] →₀ ℂ))
local notation "Raw[" S ", " C ", " d "]" =>
  ((S ⊗[ℂ] AddMonoidAlgebra ℂ C) ⊗[ℂ] BulkPoly[d])

/-- Raw tensor step: a complex-linear map `D` on the raw cone-bulk tensor algebra which
satisfies the product rule relative to `coneBulkConstantTerm`, kills the scalar copy and
every curve monomial, and takes the value `1` on one even bulk generator and `0` on the
others, is the singleton cone-tensor coefficient at that generator. No completion,
Laurent data, or operators. -/
@[blueprint "HodgeAtoms.rawDerivation_singletonBulkCoefficient"]
theorem rawDerivation_singletonBulkCoefficient
    {S : Type} [CommRing S] [Algebra ℂ S]
    {C : Type} [AddCommMonoid C]
    {d : {k : ℕ // 0 < k} → ℕ}
    (k : {k : ℕ // 0 < k}) (hk : Even (d k))
    (D : Raw[S, C, d] →ₗ[ℂ] S)
    (hLeib : ∀ x y : Raw[S, C, d], D (x * y) =
      coneBulkConstantTerm ℂ S C d x * D y +
        D x * coneBulkConstantTerm ℂ S C d y)
    (hScalar : ∀ s : S, D (((s ⊗ₜ[ℂ] (1 : AddMonoidAlgebra ℂ C)) ⊗ₜ[ℂ]
        (1 : BulkPoly[d]))) = 0)
    (hCurve : ∀ c : C, D ((((1 : S) ⊗ₜ[ℂ] AddMonoidAlgebra.single c (1 : ℂ)) ⊗ₜ[ℂ]
        (1 : BulkPoly[d]))) = 0)
    (hBulk : ∀ l : {k : ℕ // 0 < k},
      D ((((1 : S) ⊗ₜ[ℂ] (1 : AddMonoidAlgebra ℂ C)) ⊗ₜ[ℂ]
        natBulkGenerator ℂ d l)) = if k = l then (1 : S) else 0) :
    D = coneTensorCoefficient d (0 : C) (Finsupp.single ⟨k, hk⟩ 1, ∅) := by
  classical
  have hD1 : D (1 : Raw[S, C, d]) = 0 := by
    have hone : (((1 : S) ⊗ₜ[ℂ] (1 : AddMonoidAlgebra ℂ C)) ⊗ₜ[ℂ] (1 : BulkPoly[d])) =
        1 := by
      simp [Algebra.TensorProduct.one_def]
    rw [← hone]
    exact hScalar 1
  have hDcurveGen : ∀ u : AddMonoidAlgebra ℂ C,
      D ((((1 : S) ⊗ₜ[ℂ] u) ⊗ₜ[ℂ] (1 : BulkPoly[d]))) = 0 := by
    intro u
    induction u using AddMonoidAlgebra.induction_on with
    | of c =>
      have hc : AddMonoidAlgebra.of ℂ C (Multiplicative.ofAdd c) =
          AddMonoidAlgebra.single c (1 : ℂ) :=
        AddMonoidAlgebra.of_apply (Multiplicative.ofAdd c)
      rw [hc]
      exact hCurve c
    | add u v hu hv =>
      simp only [TensorProduct.tmul_add, TensorProduct.add_tmul, map_add, hu, hv, add_zero]
    | smul r u hu =>
      simp only [TensorProduct.tmul_smul, TensorProduct.smul_tmul, map_smul, hu, smul_zero]
  have hctscalar : ∀ s : S, coneBulkConstantTerm ℂ S C d
      (((s ⊗ₜ[ℂ] (1 : AddMonoidAlgebra ℂ C)) ⊗ₜ[ℂ] (1 : BulkPoly[d]))) = s := by
    intro s
    rw [coneBulkConstantTerm_tmul]
    simp [Algebra.TensorProduct.one_def, Module.Basis.tensorProduct_repr_tmul_apply,
      MvPolynomial.basisMonomials_repr_apply, Module.Basis.exteriorAlgebra_repr_empty]
  have hctbulk : ∀ v : BulkPoly[d],
      coneBulkConstantTerm ℂ S C d
          ((((1 : S) ⊗ₜ[ℂ] (1 : AddMonoidAlgebra ℂ C)) ⊗ₜ[ℂ] v)) =
        (((MvPolynomial.basisMonomials EvenIdx[d] ℂ).tensorProduct
          (Finsupp.basisSingleOne (R := ℂ) (ι := OddIdx[d])).ExteriorAlgebra).repr v
          (0, ∅)) • (1 : S) := by
    intro v
    rw [coneBulkConstantTerm_tmul]
    simp
  have hDodd : ∀ b : ExteriorAlgebra ℂ (OddIdx[d] →₀ ℂ),
      D ((((1 : S) ⊗ₜ[ℂ] (1 : AddMonoidAlgebra ℂ C)) ⊗ₜ[ℂ]
        ((1 : MvPolynomial EvenIdx[d] ℂ) ⊗ₜ[ℂ] b))) = 0 := by
    intro b
    induction b using ExteriorAlgebra.induction with
    | algebraMap r =>
      have hraw : ((((1 : S) ⊗ₜ[ℂ] (1 : AddMonoidAlgebra ℂ C)) ⊗ₜ[ℂ]
          ((1 : MvPolynomial EvenIdx[d] ℂ) ⊗ₜ[ℂ]
            algebraMap ℂ (ExteriorAlgebra ℂ (OddIdx[d] →₀ ℂ)) r))) =
          r • (1 : Raw[S, C, d]) := by
        simp [Algebra.algebraMap_eq_smul_one, TensorProduct.tmul_smul,
          Algebra.TensorProduct.one_def]
      rw [hraw, map_smul, hD1, smul_zero]
    | ι x =>
      have hι : ∀ x : (OddIdx[d] →₀ ℂ),
          D ((((1 : S) ⊗ₜ[ℂ] (1 : AddMonoidAlgebra ℂ C)) ⊗ₜ[ℂ]
            ((1 : MvPolynomial EvenIdx[d] ℂ) ⊗ₜ[ℂ] ExteriorAlgebra.ι ℂ x))) = 0 := by
        intro x
        induction x using Finsupp.induction with
        | zero => simp
        | single_add l r x _ _ ih =>
          have hgen : ∀ r : ℂ,
              D ((((1 : S) ⊗ₜ[ℂ] (1 : AddMonoidAlgebra ℂ C)) ⊗ₜ[ℂ]
                ((1 : MvPolynomial EvenIdx[d] ℂ) ⊗ₜ[ℂ]
                  ExteriorAlgebra.ι ℂ (Finsupp.single l r)))) = 0 := by
            intro r
            have hne : k ≠ l.1 := by
              rintro rfl
              exact (Nat.not_even_iff_odd.mpr l.2) hk
            have h1 : ExteriorAlgebra.ι ℂ (Finsupp.single l r) =
                r • ExteriorAlgebra.ι ℂ (Finsupp.single l (1 : ℂ)) := by
              simp [← map_smul, Finsupp.smul_single]
            rw [h1]
            simp only [TensorProduct.tmul_smul, map_smul]
            rw [← natBulkGenerator_of_odd ℂ d l.1 l.2, hBulk, ite_eq_right hne, smul_zero]
          simp only [map_add, TensorProduct.tmul_add, hgen r, ih, zero_add]
      exact hι x
    | mul b₁ b₂ hb₁ hb₂ =>
      have hprod : ((((1 : S) ⊗ₜ[ℂ] (1 : AddMonoidAlgebra ℂ C)) ⊗ₜ[ℂ]
            ((1 : MvPolynomial EvenIdx[d] ℂ) ⊗ₜ[ℂ] (b₁ * b₂)))) =
          ((((1 : S) ⊗ₜ[ℂ] (1 : AddMonoidAlgebra ℂ C)) ⊗ₜ[ℂ]
            ((1 : MvPolynomial EvenIdx[d] ℂ) ⊗ₜ[ℂ] b₁))) *
          ((((1 : S) ⊗ₜ[ℂ] (1 : AddMonoidAlgebra ℂ C)) ⊗ₜ[ℂ]
            ((1 : MvPolynomial EvenIdx[d] ℂ) ⊗ₜ[ℂ] b₂))) := by
        simp [Algebra.TensorProduct.tmul_mul_tmul]
      rw [hprod, hLeib, hb₁, hb₂]
      simp
    | add b₁ b₂ hb₁ hb₂ =>
      simp only [TensorProduct.tmul_add, map_add, hb₁, hb₂, add_zero]
  have hsingle_ne : Finsupp.single (⟨k, hk⟩ : EvenIdx[d]) (1 : ℕ) ≠ 0 :=
    Finsupp.single_ne_zero.mpr one_ne_zero
  have hDeven : ∀ a : MvPolynomial EvenIdx[d] ℂ,
      D ((((1 : S) ⊗ₜ[ℂ] (1 : AddMonoidAlgebra ℂ C)) ⊗ₜ[ℂ]
        (a ⊗ₜ[ℂ] (1 : ExteriorAlgebra ℂ (OddIdx[d] →₀ ℂ))))) =
        (a.coeff (Finsupp.single ⟨k, hk⟩ 1)) • (1 : S) := by
    intro a
    induction a using MvPolynomial.induction_on with
    | C r =>
      have hraw : ((((1 : S) ⊗ₜ[ℂ] (1 : AddMonoidAlgebra ℂ C)) ⊗ₜ[ℂ]
            ((MvPolynomial.C r) ⊗ₜ[ℂ] (1 : ExteriorAlgebra ℂ (OddIdx[d] →₀ ℂ))))) =
          r • (1 : Raw[S, C, d]) := by
        rw [MvPolynomial.C_eq_algebraMap, Algebra.algebraMap_eq_smul_one,
          TensorProduct.smul_tmul, TensorProduct.tmul_smul]
        simp [Algebra.TensorProduct.one_def]
      rw [hraw, map_smul, hD1, smul_zero, MvPolynomial.coeff_C,
        ite_eq_right (Ne.symm hsingle_ne), zero_smul]
    | add a b ha hb =>
      rw [TensorProduct.add_tmul, TensorProduct.tmul_add, map_add, ha, hb,
        AddMonoidAlgebra.coeff_add]
      simp [Finsupp.add_apply, add_smul]
    | mul_X a l ha =>
      have hprod : ((((1 : S) ⊗ₜ[ℂ] (1 : AddMonoidAlgebra ℂ C)) ⊗ₜ[ℂ]
            ((a * MvPolynomial.X l) ⊗ₜ[ℂ]
              (1 : ExteriorAlgebra ℂ (OddIdx[d] →₀ ℂ))))) =
          ((((1 : S) ⊗ₜ[ℂ] (1 : AddMonoidAlgebra ℂ C)) ⊗ₜ[ℂ]
            (a ⊗ₜ[ℂ] (1 : ExteriorAlgebra ℂ (OddIdx[d] →₀ ℂ))))) *
          ((((1 : S) ⊗ₜ[ℂ] (1 : AddMonoidAlgebra ℂ C)) ⊗ₜ[ℂ]
            ((MvPolynomial.X l) ⊗ₜ[ℂ]
              (1 : ExteriorAlgebra ℂ (OddIdx[d] →₀ ℂ))))) := by
        simp [Algebra.TensorProduct.tmul_mul_tmul]
      have hcta : coneBulkConstantTerm ℂ S C d
          ((((1 : S) ⊗ₜ[ℂ] (1 : AddMonoidAlgebra ℂ C)) ⊗ₜ[ℂ]
            (a ⊗ₜ[ℂ] (1 : ExteriorAlgebra ℂ (OddIdx[d] →₀ ℂ))))) =
          (a.coeff 0) • (1 : S) := by
        rw [hctbulk]
        simp [Module.Basis.tensorProduct_repr_tmul_apply,
          MvPolynomial.basisMonomials_repr_apply, Module.Basis.exteriorAlgebra_repr_empty]
      have hctX : coneBulkConstantTerm ℂ S C d
          ((((1 : S) ⊗ₜ[ℂ] (1 : AddMonoidAlgebra ℂ C)) ⊗ₜ[ℂ]
            ((MvPolynomial.X l) ⊗ₜ[ℂ]
              (1 : ExteriorAlgebra ℂ (OddIdx[d] →₀ ℂ))))) = 0 := by
        rw [hctbulk]
        simp [Module.Basis.tensorProduct_repr_tmul_apply,
          MvPolynomial.basisMonomials_repr_apply, Module.Basis.exteriorAlgebra_repr_empty,
          MvPolynomial.coeff_X, Finsupp.single_ne_zero.mpr one_ne_zero]
      have hDX : D ((((1 : S) ⊗ₜ[ℂ] (1 : AddMonoidAlgebra ℂ C)) ⊗ₜ[ℂ]
            ((MvPolynomial.X l) ⊗ₜ[ℂ]
              (1 : ExteriorAlgebra ℂ (OddIdx[d] →₀ ℂ))))) =
          if l = ⟨k, hk⟩ then (1 : S) else 0 := by
        have h := hBulk l.1
        rw [natBulkGenerator_of_even ℂ d l.1 l.2] at h
        by_cases hl : l = ⟨k, hk⟩
        · subst hl
          rw [ite_eq_left rfl] at h ⊢
          exact h
        · have hne : k ≠ l.1 := by
            intro hk_eq
            exact hl (Subtype.ext hk_eq.symm)
          rw [ite_eq_right hne] at h
          rw [ite_eq_right hl]
          exact h
      by_cases hl : l = ⟨k, hk⟩
      · subst hl
        rw [hprod, hLeib, hcta, hctX, ha, hDX, ite_eq_left rfl]
        have hc : (a * MvPolynomial.X (⟨k, hk⟩ : EvenIdx[d])).coeff
            (Finsupp.single (⟨k, hk⟩ : EvenIdx[d]) (1 : ℕ)) = a.coeff 0 := by
          simpa [zero_add] using
            (MvPolynomial.coeff_mul_X (0 : EvenIdx[d] →₀ ℕ) (⟨k, hk⟩ : EvenIdx[d]) a)
        rw [hc]
        simp
      · have hcoeff0 : (a * MvPolynomial.X l).coeff
            (Finsupp.single (⟨k, hk⟩ : EvenIdx[d]) (1 : ℕ)) = 0 := by
          -- `support_mul` is only an inclusion, so it cannot be used as a rewrite.
          rw [MvPolynomial.coeff_mul_X']
          have hmem : l ∉ (Finsupp.single (⟨k, hk⟩ : EvenIdx[d]) (1 : ℕ)).support := by
            rw [Finsupp.support_single (⟨k, hk⟩ : EvenIdx[d]) one_ne_zero]
            intro hmem
            exact hl (by simpa using hmem)
          rw [ite_eq_right hmem]
        rw [hprod, hLeib, hcta, hctX, ha, hDX, ite_eq_right hl, hcoeff0]
        simp
  have hDbulk : ∀ v : BulkPoly[d],
      D ((((1 : S) ⊗ₜ[ℂ] (1 : AddMonoidAlgebra ℂ C)) ⊗ₜ[ℂ] v)) =
        (((MvPolynomial.basisMonomials EvenIdx[d] ℂ).tensorProduct
          (Finsupp.basisSingleOne (R := ℂ) (ι := OddIdx[d])).ExteriorAlgebra).repr v
          (Finsupp.single ⟨k, hk⟩ 1, ∅)) • (1 : S) := by
    intro v
    induction v using TensorProduct.inductionOn with
    | add x y hx hy =>
      rw [TensorProduct.tmul_add, map_add, hx, hy, map_add]
      simp [add_smul]
    | tmul a b =>
      have hprod : ((((1 : S) ⊗ₜ[ℂ] (1 : AddMonoidAlgebra ℂ C)) ⊗ₜ[ℂ] (a ⊗ₜ[ℂ] b))) =
          ((((1 : S) ⊗ₜ[ℂ] (1 : AddMonoidAlgebra ℂ C)) ⊗ₜ[ℂ]
            (a ⊗ₜ[ℂ] (1 : ExteriorAlgebra ℂ (OddIdx[d] →₀ ℂ))))) *
          ((((1 : S) ⊗ₜ[ℂ] (1 : AddMonoidAlgebra ℂ C)) ⊗ₜ[ℂ]
            ((1 : MvPolynomial EvenIdx[d] ℂ) ⊗ₜ[ℂ] b))) := by
        simp [Algebra.TensorProduct.tmul_mul_tmul]
      have e1 : ((MvPolynomial.basisMonomials EvenIdx[d] ℂ).tensorProduct
          (Finsupp.basisSingleOne (R := ℂ) (ι := OddIdx[d])).ExteriorAlgebra).repr
            (a ⊗ₜ[ℂ] b) (Finsupp.single ⟨k, hk⟩ 1, ∅) =
          ((Finsupp.basisSingleOne (R := ℂ) (ι := OddIdx[d])).ExteriorAlgebra).repr b ∅ *
            a.coeff (Finsupp.single ⟨k, hk⟩ 1) := by
        rw [Module.Basis.tensorProduct_repr_tmul_apply,
          MvPolynomial.basisMonomials_repr_apply, smul_eq_mul]
      have e2 : ((MvPolynomial.basisMonomials EvenIdx[d] ℂ).tensorProduct
          (Finsupp.basisSingleOne (R := ℂ) (ι := OddIdx[d])).ExteriorAlgebra).repr
            ((1 : MvPolynomial EvenIdx[d] ℂ) ⊗ₜ[ℂ] b) (0, ∅) =
          ((Finsupp.basisSingleOne (R := ℂ) (ι := OddIdx[d])).ExteriorAlgebra).repr b ∅ := by
        rw [Module.Basis.tensorProduct_repr_tmul_apply,
          MvPolynomial.basisMonomials_repr_apply]
        simp
      rw [hprod, hLeib, hDeven a, hDodd b, hctbulk, hctbulk, e2, e1]
      simp
      rw [smul_smul, mul_comm]
  have hRaw : ∀ p : Raw[S, C, d],
      coneTensorCoefficient d (0 : C) (Finsupp.single ⟨k, hk⟩ 1, ∅) p = D p := by
    intro p
    induction p using TensorProduct.inductionOn with
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul y v =>
      induction y using TensorProduct.inductionOn with
      | add x y hx hy =>
        simp only [TensorProduct.add_tmul, map_add, hx, hy]
      | tmul s u =>
        have hprod : (((s ⊗ₜ[ℂ] u) ⊗ₜ[ℂ] v) : Raw[S, C, d]) =
            (((s ⊗ₜ[ℂ] (1 : AddMonoidAlgebra ℂ C)) ⊗ₜ[ℂ] (1 : BulkPoly[d]))) *
            (((((1 : S) ⊗ₜ[ℂ] u) ⊗ₜ[ℂ] (1 : BulkPoly[d]))) *
            ((((1 : S) ⊗ₜ[ℂ] (1 : AddMonoidAlgebra ℂ C)) ⊗ₜ[ℂ] v))) := by
          simp [Algebra.TensorProduct.tmul_mul_tmul]
        have hctcurve : coneBulkConstantTerm ℂ S C d
            ((((1 : S) ⊗ₜ[ℂ] u) ⊗ₜ[ℂ] (1 : BulkPoly[d]))) =
            (u.coeff 0) • (1 : S) := by
          rw [coneBulkConstantTerm_tmul]
          simp [Algebra.TensorProduct.one_def, Module.Basis.tensorProduct_repr_tmul_apply,
            MvPolynomial.basisMonomials_repr_apply, Module.Basis.exteriorAlgebra_repr_empty]
        rw [coneTensorCoefficient_tmul, hprod, hLeib, hLeib, hScalar s, hDcurveGen u,
          hctscalar s, hctcurve, hDbulk v]
        simp only [zero_mul, add_zero]
        simp [smul_smul, mul_comm]
  exact LinearMap.ext fun p => (hRaw p).symm

end HodgeAtoms

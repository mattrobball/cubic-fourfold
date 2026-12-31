module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.finite_cone_bulk_completion
public import HodgeAtoms.Nodes.«def».iritani.graded_novikov_bulk.action.coefficient.basic
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.target_completion_public.coneBulkCompletedAlgebra
public import Mathlib.Data.Finsupp.Antidiagonal
import HodgeAtoms.Nodes.«def».iritani.graded_novikov_bulk.action.coefficient.bulk_product
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_tensor_coefficient.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_bulk_coefficient.api
import HodgeAtoms.Nodes.«def».qrr_admissible_completion.degreewise_level_alg_hom
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_similarity.euler_intertwining.child1.cone_bulk_z_coefficient_ext.level_lift_sum_rep
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.child1.finite_cone_bulk_product_approx

/-!
The coefficients of a product in the cone-bulk completion.
-/

public noncomputable section

open scoped TensorProduct DirectSum
namespace HodgeAtoms.BlowupCoefficientRings

local notation "Idx[" d "]" => (({a // Even (d a)} →₀ ℕ) × Finset {a // Odd (d a)})
local notation "Raw[" S "," M "," d "]" =>
  ((S ⊗[ℂ] AddMonoidAlgebra ℂ M) ⊗[ℂ]
    (MvPolynomial {a // Even (d a)} ℂ ⊗[ℂ] ExteriorAlgebra ℂ ({a // Odd (d a)} →₀ ℂ)))

open scoped Classical in
/-- The coefficient of a product of two uncompleted cone-bulk polynomials: the convolution over the
curve classes, the even exponents and the odd subsets, with the sign of the odd monomials. -/
private theorem coneTensorCoefficient_mul
    {S M : Type} [CommRing S] [Algebra ℂ S] [AddCommMonoid M] [Finset.HasAntidiagonal M]
    (d : {a : ℕ // 0 < a} → ℕ) (β : M) (ν : Idx[d]) (u z : Raw[S,M,d]) :
    coneTensorCoefficient (R := ℂ) (S := S) d β ν (u * z) =
      ∑ e ∈ Finset.antidiagonal β, ∑ p ∈ Finset.antidiagonal ν.1, ∑ s ∈ ν.2.powerset,
        oddMonomialSign d s (ν.2 \ s) •
          (coneTensorCoefficient (R := ℂ) (S := S) d e.1 (p.1, s) u *
            coneTensorCoefficient (R := ℂ) (S := S) d e.2 (p.2, ν.2 \ s) z) := by
  have hadd : ∀ a b c : Raw[S,M,d], (a + b) * c = a * c + b * c := by
    letI : Ring (MvPolynomial {a // Even (d a)} ℂ ⊗[ℂ]
      ExteriorAlgebra ℂ ({a // Odd (d a)} →₀ ℂ)) := Algebra.TensorProduct.instRing
    letI : Ring (S ⊗[ℂ] AddMonoidAlgebra ℂ M) := Algebra.TensorProduct.instRing
    letI : Ring (Raw[S,M,d]) := Algebra.TensorProduct.instRing
    exact fun a b c => add_mul a b c
  have hadd' : ∀ a b c : Raw[S,M,d], a * (b + c) = a * b + a * c := by
    letI : Ring (MvPolynomial {a // Even (d a)} ℂ ⊗[ℂ]
      ExteriorAlgebra ℂ ({a // Odd (d a)} →₀ ℂ)) := Algebra.TensorProduct.instRing
    letI : Ring (S ⊗[ℂ] AddMonoidAlgebra ℂ M) := Algebra.TensorProduct.instRing
    letI : Ring (Raw[S,M,d]) := Algebra.TensorProduct.instRing
    exact fun a b c => mul_add a b c
  induction u using TensorProduct.inductionOn generalizing z with
  | add u1 u2 ih1 ih2 =>
    simp only [hadd, add_mul, map_add, Finset.sum_add_distrib, smul_add, ih1, ih2]
  | tmul a1 b1 =>
    induction a1 using TensorProduct.inductionOn generalizing z with
    | add a11 a12 ih1 ih2 =>
      simp only [TensorProduct.add_tmul, hadd, add_mul, map_add, Finset.sum_add_distrib, smul_add,
        ih1, ih2]
    | tmul p m1 =>
      induction z using TensorProduct.inductionOn with
      | add z1 z2 ih1 ih2 =>
        simp only [hadd', mul_add, map_add, Finset.sum_add_distrib, smul_add, ih1, ih2]
      | tmul x2 b2 =>
        induction x2 using TensorProduct.inductionOn with
        | add x21 x22 ih1 ih2 =>
          simp only [TensorProduct.add_tmul, hadd', mul_add, map_add, Finset.sum_add_distrib, smul_add,
            ih1, ih2]
        | tmul h m2 =>
          let B := (MvPolynomial.basisMonomials {a // Even (d a)} ℂ).tensorProduct
            (Finsupp.basisSingleOne (R := ℂ) (ι := {a // Odd (d a)})).ExteriorAlgebra
          have hterm : ∀ (e : M × M) (pp : ({a // Even (d a)} →₀ ℕ) × ({a // Even (d a)} →₀ ℕ))
              (s : Finset {a // Odd (d a)}),
              oddMonomialSign d s (ν.2 \ s) •
                (coneTensorCoefficient (R := ℂ) (S := S) d e.1 (pp.1, s) ((p ⊗ₜ[ℂ] m1) ⊗ₜ[ℂ] b1) *
                  coneTensorCoefficient (R := ℂ) (S := S) d e.2 (pp.2, ν.2 \ s)
                    ((h ⊗ₜ[ℂ] m2) ⊗ₜ[ℂ] b2)) =
              ((((oddMonomialSign d s (ν.2 \ s) : ℤ) : ℂ) *
                (B.repr b1 (pp.1, s) * B.repr b2 (pp.2, ν.2 \ s))) *
                (m1.coeff e.1 * m2.coeff e.2)) • (p * h) := by
            intro e pp s
            rw [coneTensorCoefficient_tmul, coneTensorCoefficient_tmul,
              ← Int.cast_smul_eq_zsmul ℂ (oddMonomialSign d s (ν.2 \ s)) _]
            simp only [smul_smul, smul_mul_smul_comm]
            have hsc : ∀ (a b : ℂ), a = b → a • (p * h) = b • (p * h) :=
              fun a b hab => by rw [hab]
            apply hsc
            ring
          rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
            coneTensorCoefficient_tmul, bulkBasis_repr_mul,
            AddMonoidAlgebra.coeff_mul_antidiag m1 m2 β _ Finset.mem_antidiagonal,
            smul_smul, Finset.sum_mul_sum]
          simp only [Finset.sum_mul, Finset.sum_smul, hterm]
          rw [Finset.sum_comm]

/-- A completed element has a polynomial approximation with the same coefficients up to any given
level. -/
private theorem exists_raw_approximation
    {S M : Type} [CommRing S] [Algebra ℂ S] [AddCommMonoid M]
    {GS : ℤ → Submodule ℂ S} {degM : M →+ ℤ} {wt : M →+ ℝ} {d : {a : ℕ // 0 < a} → ℕ}
    (data : ConeBulkCompletionData ℂ S GS M degM wt d) (x : coneBulkCompletedAlgebra data)
    (N : ℕ) :
    ∃ q : Raw[S,M,d], ∀ (β : M) (ν : Idx[d]), coneBulkCoefficientLevel wt β ν ≤ N →
      coneTensorCoefficient (R := ℂ) (S := S) d β ν q = coneBulkCoefficient data β ν x := by
  classical
  choose r hr using (fun (i : ℤ) => degreewiseCompletion_exists_rep data.quotData N i
    (degreewiseCompletionComponent data.quotData x i))
  refine ⟨∑ i ∈ (show ⨁ j : ℤ, ↥((data.quotData.quotientTower j).lim) from x).support,
    (r i : Raw[S,M,d]), fun β ν hν => ?_⟩
  rw [coneBulkCoefficient_eq_levelLift]
  exact (degreewiseCompletionLevelLift_eq_sum_rep data.quotData x r hr hν
    (coneTensorCoefficient (R := ℂ) (S := S) d β ν)
    (coneTensorCoefficient_eq_zero_of_mem data β ν)).symm

open scoped Classical in
/-- The coefficient of a product in the cone-bulk completion, at the curve class `β` and the bulk
monomial `ν`: the finite convolution over the decompositions of `β`, of the even exponents and of
the odd subset, with the sign of the product of the two odd monomials. -/
theorem coneBulkCoefficient_mul
    {S M : Type} [CommRing S] [Algebra ℂ S] [AddCommMonoid M] [Finset.HasAntidiagonal M]
    {GS : ℤ → Submodule ℂ S} {degM : M →+ ℤ} {wt : M →+ ℝ} {d : {a : ℕ // 0 < a} → ℕ}
    (data : ConeBulkCompletionData ℂ S GS M degM wt d) (x y : coneBulkCompletedAlgebra data)
    (β : M) (ν : Idx[d]) :
    coneBulkCoefficient data β ν (x * y) =
      ∑ e ∈ Finset.antidiagonal β, ∑ p ∈ Finset.antidiagonal ν.1, ∑ s ∈ ν.2.powerset,
        oddMonomialSign d s (ν.2 \ s) •
          (coneBulkCoefficient data e.1 (p.1, s) x *
            coneBulkCoefficient data e.2 (p.2, ν.2 \ s) y) := by
  let T := Finset.antidiagonal β ×ˢ (Finset.antidiagonal ν.1 ×ˢ ν.2.powerset)
  obtain ⟨N, hN⟩ := Finset.exists_le
    (insert (coneBulkCoefficientLevel wt β ν)
      (T.image (fun t => coneBulkCoefficientLevel wt t.1.1 (t.2.1.1, t.2.2)) ∪
        T.image (fun t => coneBulkCoefficientLevel wt t.1.2 (t.2.1.2, ν.2 \ t.2.2))))
  obtain ⟨p, hp⟩ := exists_raw_approximation data x (N + 2)
  obtain ⟨q, hq⟩ := exists_raw_approximation data y (N + 2)
  rw [← finiteConeBulkProductApprox data x y p q N hp hq β ν (hN _ (Finset.mem_insert_self _ _)),
    coneTensorCoefficient_mul]
  refine Finset.sum_congr rfl fun e he => Finset.sum_congr rfl fun a ha =>
    Finset.sum_congr rfl fun s hs => ?_
  have ht : (e, a, s) ∈ T := Finset.mem_product.mpr ⟨he, Finset.mem_product.mpr ⟨ha, hs⟩⟩
  rw [hp e.1 (a.1, s) ((hN _ (Finset.mem_insert_of_mem (Finset.mem_union_left _
      (Finset.mem_image_of_mem _ ht)))).trans (Nat.le_add_right N 2)),
    hq e.2 (a.2, ν.2 \ s) ((hN _ (Finset.mem_insert_of_mem (Finset.mem_union_right _
      (Finset.mem_image_of_mem _ ht)))).trans (Nat.le_add_right N 2))]

end HodgeAtoms.BlowupCoefficientRings

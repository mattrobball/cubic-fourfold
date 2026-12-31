module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.finite_cone_bulk_completion
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.target_completion_public.coneBulkCompletedAlgebra

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_bulk_coefficient.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_laurent_product_test
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_similarity.euler_intertwining.child1.cone_bulk_z_coefficient_ext.level_lift_sum_rep
import HodgeAtoms.Nodes.«def».qrr_admissible_completion.degreewise_level_alg_hom
import HodgeAtoms.Nodes.«def».qrr_admissible_completion.degreewise_level_alg_hom_public.degreewiseCompletionLevelLift_mul

public noncomputable section

open scoped TensorProduct DirectSum
namespace HodgeAtoms.BlowupCoefficientRings

local notation "Idx[" d "]" => (({a // Even (d a)} →₀ ℕ) × Finset {a // Odd (d a)})
local notation "Raw[" R "," S "," M "," d "]" =>
  ((S ⊗[R] AddMonoidAlgebra R M) ⊗[R]
    (MvPolynomial {a // Even (d a)} R ⊗[R] ExteriorAlgebra R ({a // Odd (d a)} →₀ R)))

/-- Product coefficients are determined by sufficiently deep polynomial approximations. -/
@[blueprint "finite_cone_bulk_product_approx"]
theorem finiteConeBulkProductApprox
    {R S M : Type} [CommRing R] [CommRing S] [Algebra R S] [AddCommMonoid M]
    {GS : ℤ → Submodule R S} {degM : M →+ ℤ} {wt : M →+ ℝ}
    {d : {a : ℕ // 0 < a} → ℕ}
    (data : ConeBulkCompletionData R S GS M degM wt d)
    (z w : coneBulkCompletedAlgebra data) (p q : Raw[R,S,M,d]) (N : ℕ)
    (hp : ∀ (β : M) (ν : Idx[d]), coneBulkCoefficientLevel wt β ν ≤ N + 2 →
      coneTensorCoefficient (R := R) (S := S) d β ν p = coneBulkCoefficient data β ν z)
    (hq : ∀ (β : M) (ν : Idx[d]), coneBulkCoefficientLevel wt β ν ≤ N + 2 →
      coneTensorCoefficient (R := R) (S := S) d β ν q = coneBulkCoefficient data β ν w) :
    ∀ (β : M) (ν : Idx[d]), coneBulkCoefficientLevel wt β ν ≤ N →
      coneTensorCoefficient (R := R) (S := S) d β ν (p * q) = coneBulkCoefficient data β ν (z * w) := by
  classical
  letI : Ring (MvPolynomial {a // Even (d a)} R ⊗[R]
      ExteriorAlgebra R ({a // Odd (d a)} →₀ R)) := Algebra.TensorProduct.instRing
  letI : Ring (S ⊗[R] AddMonoidAlgebra R M) := Algebra.TensorProduct.instRing
  letI : Ring (Raw[R,S,M,d]) := Algebra.TensorProduct.instRing
  letI : (data.J N).IsTwoSided := data.quotData.twoSided N
  let f := Ideal.Quotient.mkₐ R (data.J N)
  have hf : ∀ x ∈ data.J N, f x = 0 := by
    intro x hx
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hx
  have approx : ∀ x : coneBulkCompletedAlgebra data, ∃ r : Raw[R,S,M,d],
      (∀ (c : M) (b : Idx[d]), coneBulkCoefficientLevel wt c b ≤ N + 2 →
        coneBulkCoefficient data c b x = coneTensorCoefficient (R := R) (S := S) d c b r) ∧
      degreewiseCompletionLevelLift data.quotData N f.toLinearMap hf x = f r := by
    intro x
    choose r hr using (fun (i : ℤ) => degreewiseCompletion_exists_rep data.quotData (N + 2) i
      (degreewiseCompletionComponent data.quotData x i))
    let raw : Raw[R,S,M,d] := ∑ i ∈ (show ⨁ j : ℤ, ↥((data.quotData.quotientTower j).lim) from x).support, (r i : Raw[R,S,M,d])
    refine ⟨raw, ?_, ?_⟩
    · intro c b hb
      rw [coneBulkCoefficient_eq_levelLift]
      exact degreewiseCompletionLevelLift_eq_sum_rep data.quotData x r hr hb
        (coneTensorCoefficient (R := R) (S := S) d c b)
        (coneTensorCoefficient_eq_zero_of_mem data c b)
    · exact degreewiseCompletionLevelLift_eq_sum_rep data.quotData x r hr (by omega) f.toLinearMap hf
  obtain ⟨a, ha, haq⟩ := approx z
  obtain ⟨b, hb, hbq⟩ := approx w
  obtain ⟨c, hc, hcq⟩ := approx (z * w)
  have hpa : p - a ∈ data.J N := by
    apply mem_level_of_coneTensorCoefficient_eq_zero data N
    intro β ν hwt hsurv
    have hl := coneBulkCoefficientLevel_le_of_surviving β ν N hwt hsurv
    rw [map_sub, hp β ν hl, ← ha β ν hl, sub_self]
  have hqb : q - b ∈ data.J N := by
    apply mem_level_of_coneTensorCoefficient_eq_zero data N
    intro β ν hwt hsurv
    have hl := coneBulkCoefficientLevel_le_of_surviving β ν N hwt hsurv
    rw [map_sub, hq β ν hl, ← hb β ν hl, sub_self]
  have hprod : p * q - c ∈ data.J N := by
    have h1 : f p = f a := by
      apply (Ideal.Quotient.eq).2 hpa
    have h2 : f q = f b := by
      apply (Ideal.Quotient.eq).2 hqb
    have h3 : f (a * b) = f c := by
      rw [map_mul, ← haq, ← hbq, ← degreewiseCompletionLevelLift_mul data.quotData N f hf, hcq]
    apply (Ideal.Quotient.eq).1
    calc
      f (p * q) = f p * f q := map_mul f p q
      _ = f a * f b := by rw [h1, h2]
      _ = f (a * b) := (map_mul f a b).symm
      _ = f c := h3
  intro β ν hlevel
  have hdesc : data.J N ≤ data.J (coneBulkCoefficientLevel wt β ν) := by
    exact (antitone_nat_of_succ_le data.quotData.descending) hlevel
  have hz := coneTensorCoefficient_eq_zero_of_mem data β ν (p * q - c) (hdesc hprod)
  rw [map_sub, sub_eq_zero] at hz
  exact hz.trans (hc β ν (by omega)).symm

end HodgeAtoms.BlowupCoefficientRings

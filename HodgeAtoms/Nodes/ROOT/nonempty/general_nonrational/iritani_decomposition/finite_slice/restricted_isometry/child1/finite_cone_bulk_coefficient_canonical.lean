module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_bulk_coefficient.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.pairing_extension.required_data.degreewise_completion_canonical_map

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.pairing_extension.required_data.degreewise_completion_canonical_map.api
import HodgeAtoms.Nodes.«def».qrr_admissible_completion.degreewise_level_alg_hom
import HodgeAtoms.Nodes.«def».qrr_admissible_completion.degreewise_level_alg_hom_public.degreewiseCompletionOf.api

public noncomputable section

namespace HodgeAtoms.BlowupCoefficientRings

open scoped TensorProduct

/-- Coefficients of a canonical polynomial image are its raw coefficients. -/
@[blueprint "finite_cone_bulk_coefficient_canonical"]
theorem finiteConeBulkCoefficientCanonical
    {R S M : Type} [CommRing R] [CommRing S] [Algebra R S] [AddCommMonoid M]
    {GS : ℤ → Submodule R S} {degM : M →+ ℤ} {wt : M →+ ℝ}
    {d : {a : ℕ // 0 < a} → ℕ}
    (data : ConeBulkCompletionData R S GS M degM wt d) (β : M)
    (ν : ({a // Even (d a)} →₀ ℕ) × Finset {a // Odd (d a)})
    (p : (S ⊗[R] AddMonoidAlgebra R M) ⊗[R]
      (MvPolynomial {a // Even (d a)} R ⊗[R] ExteriorAlgebra R ({a // Odd (d a)} →₀ R))) :
    coneBulkCoefficient data β ν (degreewiseCompletionCanonicalMap data.quotData p) =
      coneTensorCoefficient (R := R) (S := S) (M := M) d β ν p := by
  classical
  letI : Ring (MvPolynomial {a // Even (d a)} R ⊗[R]
      ExteriorAlgebra R ({a // Odd (d a)} →₀ R)) := Algebra.TensorProduct.instRing
  letI : Ring (S ⊗[R] AddMonoidAlgebra R M) := Algebra.TensorProduct.instRing
  letI : Ring ((S ⊗[R] AddMonoidAlgebra R M) ⊗[R]
      (MvPolynomial {a // Even (d a)} R ⊗[R]
        ExteriorAlgebra R ({a // Odd (d a)} →₀ R))) := Algebra.TensorProduct.instRing
  rw [coneBulkCoefficient_eq_levelLift]
  obtain ⟨y, rfl⟩ := data.quotData.internal.2 p
  induction y using DirectSum.induction_on with
  | zero => simp
  | of w g =>
    rw [DirectSum.coeAddMonoidHom_of]
    let K := fun n => ((data.J n).restrictScalars R).comap (data.grading w).subtype
    let x := TauCeti.ModuleTower.toLimQuotients K (data.quotData.kernel_antitone w) g
    have hx : TauCeti.ModuleTower.quotientsObjEquiv K (data.quotData.kernel_antitone w)
        (coneBulkCoefficientLevel wt β ν) (x.val (coneBulkCoefficientLevel wt β ν)) =
        Submodule.Quotient.mk g := by
      rw [TauCeti.ModuleTower.coe_toLimQuotients_apply,
        TauCeti.ModuleTower.quotientsObjEquiv_quotientsπ]
    have hc : degreewiseCompletionCanonicalMap data.quotData (g : _) =
        degreewiseCompletionOf data.quotData w x := by
      exact (degreewiseCompletionCanonicalMap_of_mem data.quotData w g).trans
        (degreewiseCompletionOf_apply data.quotData w x).symm
    rw [hc]
    exact degreewiseCompletionLevelLift_of data.quotData (coneBulkCoefficientLevel wt β ν)
      (coneTensorCoefficient (R := R) (S := S) (M := M) d β ν)
      (coneTensorCoefficient_eq_zero_of_mem data β ν) w x g hx
  | add a b ha hb => simp only [map_add, ha, hb]

end HodgeAtoms.BlowupCoefficientRings

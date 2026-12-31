module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.«def».qrr_admissible_completion.degreewise_level_alg_hom
public import TauCeti.RingTheory.GradedAlgebra.Quotient
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.bulk_coordinate_completion.degreewise_bulk_coordinate_completion.quotient_components_and_products.component_product_data_subsingleton
public import HodgeAtoms.Nodes.«def».qrr_admissible_completion.coefficient_ring_public.poly_algebraMap_mem
public import HodgeAtoms.Nodes.«def».qrr_admissible_completion.degreewise_level_alg_hom_public.degreewiseCompletionOf

@[expose] public noncomputable section

open scoped TensorProduct DirectSum

namespace HodgeAtoms.QRR

variable {Γ J : Type} [AddCommMonoid Γ] [LinearOrder J]
  (degΓ : Γ →+ ℤ) (ω : Γ → ℝ) (degx : J → ℤ) (pos : J → ℕ)




theorem eq_polyQuotientData (d : QuotientComponentProductData (polyGrading degΓ degx).piece
    (fun w n => ((filtration ω degx pos n).restrictScalars ℂ).comap
      ((polyGrading degΓ degx).piece w).subtype)
    (filtration ω degx pos) (poly_algebraMap_mem degΓ degx) (poly_mul_mem degΓ degx)) :
    d = polyQuotientData degΓ ω degx pos :=
  (QuotientComponentProductData.subsingleton _ _ _ _ _).elim d _





theorem stageProjection_of (n : ℕ) (w : ℤ)
    (x : ((polyQuotientData degΓ ω degx pos).quotientTower w).lim)
    (g : (polyGrading degΓ degx).piece w)
    (hg : TauCeti.ModuleTower.quotientsObjEquiv _
      ((polyQuotientData degΓ ω degx pos).kernel_antitone w) n (x.val n) =
        Submodule.Quotient.mk g) :
    stageProjection degΓ ω degx pos n
      (degreewiseCompletionOf (polyQuotientData degΓ ω degx pos) w x) =
        Ideal.Quotient.mk _ (g : Poly Γ degx) :=
  degreewiseCompletionLevelLift_of (polyQuotientData degΓ ω degx pos) n _
    (fun _ hx => Ideal.Quotient.eq_zero_iff_mem.mpr hx) w x g hg



theorem stageProjection_mem (n : ℕ) (w : ℤ)
    (x : ((polyQuotientData degΓ ω degx pos).quotientTower w).lim) :
    stageProjection degΓ ω degx pos n
      (degreewiseCompletionOf (polyQuotientData degΓ ω degx pos) w x) ∈
        TauCeti.GradedAlgebra.quotientPiece (polyGrading degΓ degx).piece
          (filtration ω degx pos n) w := by
  obtain ⟨g, hg⟩ := degreewiseCompletion_exists_rep (polyQuotientData degΓ ω degx pos) n w x
  rw [stageProjection_of degΓ ω degx pos n w x g hg]
  exact TauCeti.GradedAlgebra.mk_mem_quotientPiece _ _ g.2

end HodgeAtoms.QRR

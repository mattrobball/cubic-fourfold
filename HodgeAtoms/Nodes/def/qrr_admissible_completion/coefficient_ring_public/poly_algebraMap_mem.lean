module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.«def».qrr_admissible_completion.polynomial_filtration
public import TauCeti.RingTheory.GradedAlgebra.Quotient
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.pairing_extension.required_data.degreewise_completion_topology
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.bulk_coordinate_completion.degreewise_bulk_coordinate_completion.quotient_components_and_products_public.quotient_components_and_products
public import HodgeAtoms.Nodes.«def».qrr_admissible_completion.degreewise_level_alg_hom_public.degreewiseCompletionLevelAlgHom
public import HodgeAtoms.Nodes.«def».qrr_admissible_completion.polynomial_filtration_public.filtration_descending
public import HodgeAtoms.Nodes.«def».qrr_admissible_completion.polynomial_grading_public.poly_mul_mem

@[expose] public noncomputable section

open scoped TensorProduct DirectSum

namespace HodgeAtoms.QRR

variable {Γ J : Type} [AddCommMonoid Γ] [LinearOrder J]
  (degΓ : Γ →+ ℤ) (ω : Γ → ℝ) (degx : J → ℤ) (pos : J → ℕ)

theorem poly_algebraMap_mem (a : ℂ) :
    algebraMap ℂ (Poly Γ degx) a ∈ (polyGrading degΓ degx).piece 0 := by
  rw [Algebra.algebraMap_eq_smul_one]
  exact Submodule.smul_mem _ a (poly_one_mem degΓ degx)

theorem polyQuotientData_nonempty :
    Nonempty (QuotientComponentProductData (polyGrading degΓ degx).piece
      (fun w n => ((filtration ω degx pos n).restrictScalars ℂ).comap
        ((polyGrading degΓ degx).piece w).subtype)
      (filtration ω degx pos) (poly_algebraMap_mem degΓ degx) (poly_mul_mem degΓ degx)) := by
  have homogeneous : ∀ n (x : Poly Γ degx), x ∈ filtration ω degx pos n → ∀ w,
      (((DirectSum.component ℂ ℤ (fun w => ↥((polyGrading degΓ degx).piece w)) w)
        ((LinearEquiv.ofBijective (DirectSum.coeLinearMap (polyGrading degΓ degx).piece)
          (polyGrading degΓ degx).isInternal).symm x) : (polyGrading degΓ degx).piece w) :
        Poly Γ degx) ∈ filtration ω degx pos n := by
    intro n x hx w
    let gr := polyGradedAlgebra degx degΓ
    have hdecomp : (LinearEquiv.ofBijective (DirectSum.coeLinearMap (polyGrading degΓ degx).piece)
        (polyGrading degΓ degx).isInternal).symm x =
          DirectSum.decompose (polyGrading degΓ degx).piece x := by
      apply (polyGrading degΓ degx).isInternal.injective
      exact ((LinearEquiv.ofBijective (DirectSum.coeLinearMap (polyGrading degΓ degx).piece)
        (polyGrading degΓ degx).isInternal).apply_symm_apply x).trans
        ((DirectSum.decompose (polyGrading degΓ degx).piece).symm_apply_apply x).symm
    rw [hdecomp]
    exact filtration_isHomogeneous ω degx pos degΓ n w hx
  obtain ⟨t, pr, sc, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, -⟩ :=
    quotient_components_and_products (polyGrading degΓ degx).piece
      (polyGrading degΓ degx).isInternal (poly_one_mem degΓ degx) (poly_mul_mem degΓ degx)
      (filtration ω degx pos) (filtration_descending ω degx pos)
      (fun n => filtration_isTwoSided ω degx pos n) homogeneous
  exact ⟨{ internal := (polyGrading degΓ degx).isInternal
           one_mem := poly_one_mem degΓ degx
           kernel_iff := fun _ _ _ => Iff.rfl
           descending := filtration_descending ω degx pos
           twoSided := fun n => filtration_isTwoSided ω degx pos n
           homogeneous := filtration_isHomogeneous ω degx pos degΓ
           transition := t
           product := pr
           scalar := sc
           transition_mk := h1
           product_mk := h2
           scalar_mk := h3
           product_assoc := h4
           left_unit := h5
           right_unit := h6
           scalar_mul := h7
           scalar_central := h8
           scalar_action_left := h9
           scalar_action_right := h10
           transition_product := h11
           transition_scalar := h12
           transition_comp := h13 }⟩

/-- The products on the quotients `P_w / (I_(n+1) ∩ P_w)`. The choice does not matter: by
`eq_polyQuotientData` there is only one such datum. -/
def polyQuotientData :
    QuotientComponentProductData (polyGrading degΓ degx).piece
      (fun w n => ((filtration ω degx pos n).restrictScalars ℂ).comap
        ((polyGrading degΓ degx).piece w).subtype)
      (filtration ω degx pos) (poly_algebraMap_mem degΓ degx) (poly_mul_mem degΓ degx) :=
  Classical.choice (polyQuotientData_nonempty degΓ ω degx pos)


/-- The coefficient ring `A = ⨁_w lim_N (P / I_N)_w`. -/
abbrev coefficientRing : AlgCat ℂ :=
  degreewiseBulkCoordinateCompletion (polyQuotientData degΓ ω degx pos)

/-- The topology of the coefficient ring given by the projections to the stages. -/
@[instance_reducible]
def coefficientRingTopology : TopologicalSpace (coefficientRing degΓ ω degx pos) :=
  degreewiseCompletionTopology (polyQuotientData degΓ ω degx pos)

/-- The stage `P / I_(n+1)`. -/
abbrev Stage (n : ℕ) : Type := Poly Γ degx ⧸ filtration ω degx pos n

/-- The projection of the coefficient ring to the stage `P / I_(n+1)`. -/
def stageProjection (n : ℕ) : coefficientRing degΓ ω degx pos →ₐ[ℂ] Stage ω degx pos n :=
  degreewiseCompletionLevelAlgHom (polyQuotientData degΓ ω degx pos) n
    (Ideal.Quotient.mkₐ ℂ (filtration ω degx pos n))
    (fun _ hx => Ideal.Quotient.eq_zero_iff_mem.mpr hx)


/-- The transition map `P / I_(n+2) → P / I_(n+1)`. -/
def stageTransition (n : ℕ) : Stage ω degx pos (n + 1) →ₐ[ℂ] Stage ω degx pos n :=
  Ideal.Quotient.factorₐ ℂ (filtration_descending ω degx pos n)



end HodgeAtoms.QRR

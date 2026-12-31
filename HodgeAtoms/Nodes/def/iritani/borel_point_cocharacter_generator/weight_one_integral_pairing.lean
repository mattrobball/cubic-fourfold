module

public import HodgeAtoms.Nodes.«def».iritani.borel_point_cocharacter_generator.weight_one_euler_generates
public import HodgeAtoms.Nodes.«def».iritani.borel_point_cocharacter_generator.projective_plane_pairing
public import HodgeAtoms.Nodes.«def».integral_line_first_chern_class
import HodgeAtoms.Nodes.«def».integral_line_first_chern_class.api
import HodgeAtoms.Nodes.«def».thom_class.ulift_integral_cohomology_comparison

public noncomputable section

open CategoryTheory AlgebraicTopology Bundle

namespace HodgeAtoms

/-- The integral first Chern class of the weight-one line on projective two-space
 evaluates to one on an integral homology class. -/
theorem weightOneLineBundle_integralPairing_one :
    let P := TopCat.of (TauCeti.ComplexProjectiveSpace 2)
    ∃ τ : ↑(Singular.Homology ℤ P 2),
      (P.singularKronecker ℤ 2 (integralLineFirstChernClass
        (TauCeti.ComplexProjectiveSpace 2) ℂ (weightOneLineBundle 2).Fiber
          (Module.finrank_self ℂ))).hom τ = 1 := by
  let P := TopCat.of (TauCeti.ComplexProjectiveSpace 2)
  let α := integralLineFirstChernClass (TauCeti.ComplexProjectiveSpace 2) ℂ
    (weightOneLineBundle 2).Fiber (Module.finrank_self ℂ)
  let eul : P.integralCohomology 2 := (P.uliftIntegralCohomologyIso 2).hom
    (TauCeti.complexEulerClass (r := 0) ℂ (weightOneLineBundle 2).Fiber
      (Module.finrank_self ℂ))
  have hgen : ∀ β : P.integralCohomology 2, ∃ m : ℤ, β = m • eul :=
    weightOneLineBundle_euler_generates
  have htest : ∃ (β : P.integralCohomology 2) (τ : ↑(Singular.Homology ℤ P 2)),
      P.integralKronecker 2 β τ = 1 := complexProjectivePlane_integralPairing_one
  obtain ⟨β, τ, hβ⟩ := htest
  obtain ⟨m, hm⟩ := hgen β
  have hmul : m * P.integralKronecker 2 eul τ = 1 := by
    rw [hm, map_zsmul, LinearMap.smul_apply] at hβ
    simpa using hβ
  have heval : P.integralKronecker 2 eul τ = 1 ∨
      P.integralKronecker 2 eul τ = -1 := by
    exact Int.eq_one_or_neg_one_of_mul_eq_one (by simpa [mul_comm] using hmul)
  have hα : P.integralCohomologyEquiv 2 eul = α := by
    rw [show α = singularCohomologyULiftEquiv ℤ P 2
      (TauCeti.lineFirstChernClass ℂ (weightOneLineBundle 2).Fiber
        (Module.finrank_self ℂ)) from integralLineFirstChernClass_eq _ _ _ _]
    rw [TauCeti.lineFirstChernClass_def]
    exact uliftIntegralCohomologyIso_eq_cochainULiftIso P 2 _
  have heval' : (P.singularKronecker ℤ 2 α).hom τ = 1 ∨
      (P.singularKronecker ℤ 2 α).hom τ = -1 := by
    rw [TopCat.integralKronecker_apply, hα,
      TopCat.singularKronecker_instLinear (ModuleCat.of ℤ ℤ) P 2 α] at heval
    exact heval
  rcases heval' with h | h
  · exact ⟨τ, h⟩
  · refine ⟨-τ, ?_⟩
    change (P.singularKronecker ℤ 2 α).hom (-τ) = 1
    rw [map_neg, h]
    norm_num
end HodgeAtoms

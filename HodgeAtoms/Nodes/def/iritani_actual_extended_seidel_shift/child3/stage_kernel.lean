module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.borel_stage_gysin
import HodgeAtoms.Nodes.«def».iritani.borel_stage_gysin.api
import TauCeti.AlgebraicTopology.Cohomology.DegreeZero

public section

open CategoryTheory MonoidalCategory Bundle

namespace HodgeAtoms

/-- For a space `Y` with a continuous action of `ℂˣ` whose first finite Borel model is
path-connected, every degree-two class on that model whose restriction to `Y` vanishes
is a complex multiple of the pullback of the weight-one Chern class from complex
projective `1`-space along the finite model projection. -/
theorem borelStageRes_two_kernel (Y : Type) [TopologicalSpace Y] [MulAction ℂˣ Y]
    [ContinuousSMul ℂˣ Y] [PathConnectedSpace (borelApproximation Y 1)] :
    ∀ ξ : (borelApproximation Y 1).singularCohomology
        (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) 2,
      borelStageRes Y 1 2 ξ = 0 →
        ∃ c : ℂ, ξ = c •
          (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
            (M := ModuleCat.of ℂ ℂ)
            (TopCat.ofHom (finiteModelProjectiveProjection Y 1)) 2).hom
            (weightOneChernClass 1) := by
  classical
  intro ξ hξ
  let B : TopCat := borelApproximation Y 1
  have hexact := (borelStageGysinExact Y 1 0 (by decide) (by decide)).1
  have hrange : ξ ∈ Set.range (borelStageCupWith Y 1 (borelStageEulerClass Y 1) 0) :=
    (hexact ξ).1 hξ
  obtain ⟨u, hu⟩ := hrange
  let x₀ : B := Classical.choice (PathConnectedSpace.nonempty (X := B))
  let a : ℂ := TauCeti.singularCohomologyZeroEvalEquiv x₀ u
  let one : (borelApproximation Y 1).singularCohomology
      (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) 0 :=
    TopCat.singularCohomologyZeroOne (k := ℂ) (X := B)
  have hu_eq : u = a • one := by
    have h := (TauCeti.singularCohomologyZeroEvalEquiv x₀).symm_apply_apply u
    rw [← h, TauCeti.singularCohomologyZeroEvalEquiv_symm_apply]
  have hcup_one : borelStageCupWith Y 1 (borelStageEulerClass Y 1) 0 one =
      -((TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
          (M := ModuleCat.of ℂ ℂ)
          (TopCat.ofHom (finiteModelProjectiveProjection Y 1)) 2).hom
          (weightOneChernClass 1)) := by
    rw [borelStageCupWith_apply]
    have hun : (ρ_ (ModuleCat.of ℂ ℂ)).hom = (λ_ (ModuleCat.of ℂ ℂ)).hom :=
      (CategoryTheory.MonoidalCategory.unitors_equal (C := ModuleCat ℂ)).symm
    rw [hun]
    exact (TopCat.singularCup_singularCohomologyZeroOne_left (X := B)
        (M := ModuleCat.of ℂ ℂ) (q := 2) rfl (borelStageEulerClass Y 1)).trans
      (borelStageEulerClass_eq_neg_pullback Y 1)
  refine ⟨-a, ?_⟩
  calc
    ξ = borelStageCupWith Y 1 (borelStageEulerClass Y 1) 0 u := hu.symm
    _ = borelStageCupWith Y 1 (borelStageEulerClass Y 1) 0 (a • one) := by rw [hu_eq]
    _ = a • borelStageCupWith Y 1 (borelStageEulerClass Y 1) 0 one := by rw [map_smul]
    _ = a • -((TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
          (M := ModuleCat.of ℂ ℂ)
          (TopCat.ofHom (finiteModelProjectiveProjection Y 1)) 2).hom
          (weightOneChernClass 1)) := by rw [hcup_one]
    _ = (-a) • (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
          (M := ModuleCat.of ℂ ℂ)
          (TopCat.ofHom (finiteModelProjectiveProjection Y 1)) 2).hom
          (weightOneChernClass 1) := by rw [smul_neg, neg_smul]

end HodgeAtoms


module

public import HodgeAtoms.Nodes.change.«f9c2b36de02e2b3dd7b0ea71».borel_projection_formula
public import TauCeti.AlgebraicTopology.Cohomology.DegreeZero
import HodgeAtoms.Nodes.change.«f9c2b36de02e2b3dd7b0ea71».master_borel_pushforward_lambda.cap_base_change

public section

open CategoryTheory AlgebraicTopology.Singular MonoidalCategory

namespace HodgeAtoms

/-- A nonzero restriction in top degree detects the Gysin image of the unit. -/
theorem baseOrigin_gysin_one_ne_zero
    {d x : ℕ} {D X : Type} [TopologicalSpace D] [T2Space D] [ChartedSpace (Fin d → ℝ) D]
    [CompactSpace D] [PathConnectedSpace D] [TopologicalSpace X] [T2Space X]
    [ChartedSpace (Fin x → ℝ) X] [CompactSpace X]
    (oD : TauCeti.HomologicalOrientation D (Fin d → ℝ) d)
    (oX : TauCeti.HomologicalOrientation X (Fin x → ℝ) x)
    (j : TopCat.of D ⟶ TopCat.of X) {t : ℕ} (hs : 0 + x = t + d)
    (a : (TopCat.of X).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) d)
    (ha : (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
      (M := ModuleCat.of ℂ ℂ) j d).hom a ≠ 0) :
    bettiOrientedGysinPushforward ℂ d x D X oD oX j 0 t hs
      ((TopCat.of D).singularCohomologyZeroOne (k := ℂ)) ≠ 0 := by
  have hi : Function.Injective (homologyMap ℂ 0 j) := by
    apply homologyMap_injective_of_cohomology_surjective
    intro u
    let y : TopCat.of D := Classical.choice (inferInstance : Nonempty D)
    refine ⟨TauCeti.singularCohomologyZeroEval y u •
      (TopCat.of X).singularCohomologyZeroOne (k := ℂ), ?_⟩
    rw [map_smul]
    have hu := TauCeti.singularCohomologyMap_singularCohomologyZeroOne (k := ℂ) j
    exact (congrArg (fun b => TauCeti.singularCohomologyZeroEval y u • b) hu).trans
      (TauCeti.eq_singularCohomologyZeroEval_smul_singularCohomologyZeroOne y u).symm
  intro h
  have hfund := (bettiOrientedGysin_one_cap oD oX j (by omega) hs).symm
  rw [h, map_zero] at hfund
  have hcap := homologyMap_cap_pullback j (Nat.add_zero d) a
    (coefficientFundamentalClass ℂ d D oD)
  have hcap_unit :
      (TopCat.of D).singularCap ℂ (λ_ (ModuleCat.of ℂ ℂ)).inv
          (λ_ (ModuleCat.of ℂ ℂ)).hom d 0 d (Nat.add_zero d) =
        (TopCat.of D).singularCap ℂ (λ_ (𝟙_ (ModuleCat ℂ))).inv
          (λ_ (𝟙_ (ModuleCat ℂ))).hom d 0 d (Nat.add_zero d) :=
    TopCat.singularCap.congr_simp (TopCat.of D) ℂ _ _ (by rfl) _ _ (by rfl)
      d 0 d (Nat.add_zero d)
  rw [hfund, hcap_unit] at hcap
  apply ha
  apply (tauCap_capFundamentalClass_bijective (K := ℂ) d 0 (Nat.add_zero d) oD).1
  apply hi
  simpa only [map_zero, ModuleCat.hom_zero, LinearMap.zero_apply] using hcap

end HodgeAtoms

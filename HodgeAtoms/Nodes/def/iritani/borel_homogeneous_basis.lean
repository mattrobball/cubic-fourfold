module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.iritani.borel_cohomology_ring_carriers
public import HodgeAtoms.Nodes.def.iritani.borel_cohomology_ring_carriers_public.borelLambda
public import Other.AlgebraicGeometry.SmoothProjectiveVariety
public import Mathlib.Algebra.Polynomial.AlgebraMap
import HodgeAtoms.Nodes.def.iritani.borel_homogeneous_lifts
import HodgeAtoms.Nodes.def.iritani.borel_stage_res_surjective
import HodgeAtoms.Nodes.def.iritani.borel_stage_res_injective_low
import HodgeAtoms.Nodes.def.iritani.borel_graded_lambda_exact
import HodgeAtoms.Nodes.def.iritani.graded_quotient_homogeneous_basis
import TauCeti.Algebra.Algebra.Tower

public section

open AlgebraicGeometry

namespace HodgeAtoms

/-- If the weight-one class is regular, a basis of the fibre lifts to a
homogeneous polynomial basis containing the unit. -/
theorem borelHomogeneousBasis_of_lambda_injective (Y : SmoothProjectiveComplexVariety)
    [MulAction ℂˣ (ComplexPoint Y.over)] [ContinuousSMul ℂˣ (ComplexPoint Y.over)]
    (hinj : Function.Injective (fun v : BorelCohomologyRing (ComplexPoint Y.over) ℂ =>
      borelLambda (ComplexPoint Y.over) ℂ * v)) :
    let H := BorelCohomologyRing (ComplexPoint Y.over) ℂ
    letI : Module (Polynomial ℂ) H := Module.compHom H (Polynomial.aeval (R := ℂ)
      (borelLambda (ComplexPoint Y.over) ℂ)).toRingHom
    ∃ (N : ℕ) (basis : Module.Basis (Fin N) (Polynomial ℂ) H) (degree : Fin N → ℕ),
      (∃ j, basis j = 1) ∧ ∀ j q, q ≠ degree j → (basis j) q = 0 := by
  let Z := ComplexPoint Y.over
  let A := fun k : ℕ => (borelCohomology (ModuleCat.of ℂ ℂ) Z k : Type)
  let O := fun k : ℕ =>
    ((TopCat.of Z).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) k : Type)
  let ev := Polynomial.aeval (R := ℂ) (borelLambda Z ℂ)
  let : Module (Polynomial ℂ) (DirectSum ℕ A) := Module.compHom _ ev.toRingHom
  let : IsScalarTower ℂ (Polynomial ℂ) (DirectSum ℕ A) :=
    AlgHom.isScalarTower_compHom (M := BorelCohomologyRing Z ℂ) ev
  obtain ⟨lam, hX, hk⟩ := borelGradedLambdaExact Z
  have hi : ∀ k, Function.Injective (lam k) := by
    intro k x y he
    have hm (v : A k) : borelLambda Z ℂ * DirectSum.of A k v =
        DirectSum.of A (k + 2) (lam k v) := by
      have h := hX k v
      change Polynomial.aeval (R := ℂ) (borelLambda Z ℂ) Polynomial.X * DirectSum.of A k v = _ at h
      rw [Polynomial.aeval_X] at h
      exact h
    apply DirectSum.of_injective (β := A) k
    apply hinj
    exact (hm x).trans ((congrArg (DirectSum.of A (k + 2)) he).trans (hm y).symm)
  obtain ⟨N, b, deg, c, hu, hc⟩ := exists_borelHomogeneousLifts_with_one Y
    (borelStageRes_surjective_of_lambda_injective Z hinj)
  obtain ⟨β, hβ⟩ := gradedQuotientHomogeneousBasis (K := ℂ) (HT := A) (H := O)
    lam (fun k => borelStageRes Z k k) hX hi
    (LinearMap.ker_eq_bot.mpr (borelStageRes_injective_low Z 0 0 (by decide) (by decide)))
    (LinearMap.ker_eq_bot.mpr (borelStageRes_injective_low Z 1 1 (by decide) (by decide)))
    hk N b deg c hc
  refine ⟨N, β, deg, ?_, ?_⟩
  · obtain ⟨u, h⟩ := hu
    exact ⟨u, (hβ u).trans h⟩
  intro j q hq
  obtain ⟨x, _, hx, _, _⟩ := hc j
  rw [hβ j, hx]
  exact DirectSum.of_eq_of_ne (β := A) (deg j) q x hq

end HodgeAtoms

module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.iritani.borel_stage_gysin
public import HodgeAtoms.Nodes.def.iritani.borel_cohomology_ring_carriers_public.borelLambda
public import HodgeAtoms.Nodes.def.iritani.borel_cohomology_ring_carriers
public import Mathlib.Algebra.Polynomial.AlgebraMap
import HodgeAtoms.Nodes.def.iritani.borel_global_gysin_res_exact
import HodgeAtoms.Nodes.def.iritani.borel_gysin_global.api
import HodgeAtoms.Nodes.def.iritani.master_fourier_homogeneous_input.hat_surjective.loop_degree

public section

namespace HodgeAtoms

/-- Degreewise multiplication by the polynomial variable realizes the kernel of
fibre restriction in every degree at least two. -/
theorem borelGradedLambdaExact (Z : Type) [TopologicalSpace Z] [MulAction ℂˣ Z]
    [ContinuousSMul ℂˣ Z] :
    let A := fun k : ℕ => (borelCohomology (ModuleCat.of ℂ ℂ) Z k : Type)
    letI : Module (Polynomial ℂ) (BorelCohomologyRing Z ℂ) :=
      Module.compHom _ (Polynomial.aeval (R := ℂ) (borelLambda Z ℂ)).toRingHom
    ∃ lam : ∀ k, A k →ₗ[ℂ] A (k + 2),
      (∀ k (x : A k), (Polynomial.X : Polynomial ℂ) • DirectSum.of A k x =
        DirectSum.of A (k + 2) (lam k x)) ∧
      ∀ k, LinearMap.ker (borelStageRes Z (k + 2) (k + 2)) = LinearMap.range (lam k) := by
  intro A
  let lam : ∀ k, A k →ₗ[ℂ] A (k + 2) := fun k =>
    (DirectSum.component ℂ ℕ A (k + 2)).comp
      ((LinearMap.mulLeft ℂ (borelLambda Z ℂ)).comp (DirectSum.lof ℂ ℕ A k))
  have hm (k : ℕ) (x : A k) : borelLambda Z ℂ * DirectSum.of A k x =
      DirectSum.of A (k + 2) (lam k x) := by
    obtain ⟨a, ha⟩ := borelLambda_pow_mul_component Z (DirectSum.of A k x) k
      (fun j hj => DirectSum.of_eq_of_ne (β := A) k j x hj) 1
    rw [pow_one] at ha
    change borelLambda Z ℂ * DirectSum.of A k x = DirectSum.of A (k + 2) a at ha
    change borelLambda Z ℂ * DirectSum.of A k x =
      DirectSum.of A (k + 2) ((borelLambda Z ℂ * DirectSum.of A k x) (k + 2))
    rw [ha, DirectSum.of_eq_same]
  refine ⟨lam, ?_, ?_⟩
  · intro k x
    change Polynomial.aeval (R := ℂ) (borelLambda Z ℂ) Polynomial.X * DirectSum.of A k x = _
    rw [Polynomial.aeval_X, hm]
  intro k
  apply Submodule.ext
  intro y
  change borelStageRes Z (k + 2) (k + 2) y = 0 ↔ ∃ x : A k, lam k x = y
  let O := fun d : ℕ =>
    ((TopCat.of Z).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) d : Type)
  have he := borelGlobalGysinResExact Z k (DirectSum.of A (k + 2) y)
    (fun j hj => DirectSum.of_eq_of_ne (β := A) (k + 2) j y hj)
  rw [borelGlobalRes_of Z (k + 2) y] at he
  constructor
  · intro hy
    obtain ⟨v, hv, heq⟩ := he.mp (by rw [hy, map_zero])
    have hv' : v = DirectSum.of A k (v k) := by
      apply DirectSum.ext
      intro j
      by_cases hj : j = k
      · subst j
        rw [DirectSum.of_eq_same]
      rw [hv j hj, DirectSum.of_eq_of_ne (β := A) k j _ hj]
    refine ⟨v k, DirectSum.of_injective (β := A) (k + 2) ?_⟩
    exact (hm k (v k)).symm.trans ((congrArg (borelLambda Z ℂ * ·) hv'.symm).trans heq)
  · rintro ⟨x, rfl⟩
    apply DirectSum.of_injective (β := O) (k + 2)
    rw [map_zero]
    exact he.mpr ⟨DirectSum.of A k x, fun j hj => DirectSum.of_eq_of_ne (β := A) k j x hj,
      hm k x⟩

end HodgeAtoms

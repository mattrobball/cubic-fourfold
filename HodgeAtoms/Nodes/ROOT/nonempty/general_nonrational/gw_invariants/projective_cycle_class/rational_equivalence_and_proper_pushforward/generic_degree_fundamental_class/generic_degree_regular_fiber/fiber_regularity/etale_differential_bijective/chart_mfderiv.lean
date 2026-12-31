module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Geometry.Manifold.MFDeriv.Defs
import Mathlib.Geometry.Manifold.MFDeriv.Basic
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.Manifold
import HodgeConjecture.Lemmas.AlgebraicGeometry.Hodge.HolomorphicPoincare
public import Other.AlgebraicGeometry.ComplexPoint.Basic

@[expose] public section

open CategoryTheory AlgebraicGeometry
open scoped Manifold ContDiff

namespace HodgeAtoms

/-- An invertible Fréchet derivative in the chosen algebraic charts gives a bijective
manifold differential: mfderiv is the chart expression derivative up to chart isomorphisms. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.rational_equivalence_and_proper_pushforward.generic_degree_fundamental_class.generic_degree_regular_fiber.fiber_regularity.etale_differential_bijective.chart_mfderiv"]
theorem chart_derivative_invertible_mfderiv_bijective
    (k : ℕ)
    (A B : Over (Spec (CommRingCat.of ℂ)))
    [SmoothOfRelativeDimension k A.hom] [SmoothOfRelativeDimension k B.hom]
    (g : A ⟶ B) (x : ComplexPoint A)
    (L : (Fin k → ℂ) ≃L[ℂ] (Fin k → ℂ))
    (hL : HasFDerivAt
      (fun v => ComplexPoint.localChart B k (Point.map g x)
        (Point.map g ((ComplexPoint.localChart A k x).symm v)))
      (L : (Fin k → ℂ) →L[ℂ] (Fin k → ℂ))
      (ComplexPoint.localChart A k x x)) :
    Function.Bijective
      (mfderiv 𝓘(ℂ, Fin k → ℂ) 𝓘(ℂ, Fin k → ℂ)
        (Point.map g : ComplexPoint A → ComplexPoint B) x) := by
  let I : ModelWithCorners ℂ (Fin k → ℂ) (Fin k → ℂ) := 𝓘(ℂ, Fin k → ℂ)
  let L' : TangentSpace I x ≃L[ℂ] TangentSpace I (Point.map g x) :=
    (tangentSpaceCastModel I x).trans
      (L.trans (tangentSpaceCastModel I (Point.map g x)).symm)
  have hcast :
      (tangentSpaceCastModel I (Point.map g x)).toContinuousLinearMap.comp
        (L'.toContinuousLinearMap.comp
          (tangentSpaceCastModel I x).symm.toContinuousLinearMap) =
        (L : (Fin k → ℂ) →L[ℂ] (Fin k → ℂ)) := by
    ext v
    simp [L']
  have hmf : HasMFDerivAt I I (Point.map g) x L'.toContinuousLinearMap := by
    refine ⟨(Point.continuous_map g).continuousAt, ?_⟩
    rw [hcast]
    simpa [I, writtenInExtChartAt, mfld_simps, modelWithCornersSelf_coe,
      modelWithCornersSelf_coe_symm, Set.range_id,
      AlgebraicGeometry.ComplexPoint.chartAt_eq_localChart] using hL
  have hmf_eq : mfderiv I I (Point.map g) x = L'.toContinuousLinearMap := hmf.mfderiv
  rw [hmf_eq]
  exact L'.bijective

end HodgeAtoms

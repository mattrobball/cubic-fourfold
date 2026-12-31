module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.restricts_to_twisted_cone
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.restricts_to_twisted_cone

public section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.center_maps.finite_pushforward_fibers

namespace HodgeAtoms

open QRR

/-- The definition of a family whose restriction lies on the inverse-Euler twisted cone. -/
theorem restrictsToInverseEulerTwistedCone_iff (Y F : SmoothProjectiveComplexVariety)
    [MulAction ℂˣ (ComplexPoint Y.over)] [ContinuousSMul ℂˣ (ComplexPoint Y.over)]
    (i : F.over ⟶ Y.over) [IsClosedImmersion i.left] {W : Finset ℤ} (hW : 0 ∉ W)
    (V : W → FiniteLocallyFreeSheaf F.scheme) (A : InvertibleSheaf Y.over.left)
    {J : Type} [LinearOrder J] (degx : J → ℤ) (pos : J → ℕ)
    {ν : Type} [Fintype ν] [DecidableEq ν] (φ : Module.Basis ν ℂ (CohomologyRing F)) (deg : ν → ℕ)
    (fam : effectiveNumericalCurveClasses Y.over.hom → (J →₀ ℕ) →
      LocalizedBorelLoopCohomology (ComplexPoint Y.over) ℂ) :
    letI : MulAction ℂˣ (ComplexPoint F.over) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint F.over))
    letI : ContinuousSMul ℂˣ (ComplexPoint F.over) :=
      trivialTorusAction_continuousSMul (ComplexPoint F.over)
    RestrictsToInverseEulerTwistedCone Y F i hW V A degx pos φ deg fam ↔
      ∃ (hi : ∀ (t : ℂˣ) (q : ComplexPoint F.over),
          Point.continuousMap i (t • q) = t • Point.continuousMap i q)
        (e : effectiveNumericalCurveClasses Y.over.hom → (J →₀ ℕ) →
          LaurentSeries (LaurentPolynomial (CohomologyRing F)))
        (f : ∀ n, QRR.EulerLoopStage (energyOnEffectiveNumericalClasses Y.over.hom A) degx pos
          (CohomologyRing F) n),
        (∀ d m, CenterInverseLambdaExpansion (ComplexPoint F.over)
          (localizedBorelPullback (Point.continuousMap i) hi (fam d m)) (e d m)) ∧
        HasInverseLambdaStageCoefficients (energyOnEffectiveNumericalClasses Y.over.hom A) degx pos
          e f ∧
        IsInverseEulerTwistedConePoint F hW V (novikovDegree Y)
          (energyOnEffectiveNumericalClasses Y.over.hom A) degx pos
          (numericalInclusionPushforward i.left (Over.w i)) φ deg f :=
  Iff.rfl

end HodgeAtoms

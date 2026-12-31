module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.stage_expansion_at_zero
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.twisted_cone_point
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.center_maps.finite_pushforward_fibers.numerical_inclusion_pushforward
public import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_public.localizedBorelPullback
public import HodgeAtoms.Nodes.«def».iritani.center_inverse_lambda_expansion
public import HodgeAtoms.Nodes.«def».qrr_admissible_completion_public.novikovDegree

public section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.center_maps.finite_pushforward_fibers

namespace HodgeAtoms

open QRR

/-- The restriction to `F` of the rational family `fam`, expanded at `z = 0`, lies on the
`(V, e_T⁻¹)`-twisted cone of `F` over the Novikov monoid of `Y`, with `Q_F^d ↦ Q^{i_* d}`. -/
@[blueprint "restricts_to_inverse_euler_twisted_cone"]
def RestrictsToInverseEulerTwistedCone (Y F : SmoothProjectiveComplexVariety)
    [MulAction ℂˣ (ComplexPoint Y.over)] [ContinuousSMul ℂˣ (ComplexPoint Y.over)]
    (i : F.over ⟶ Y.over) [IsClosedImmersion i.left] {W : Finset ℤ} (hW : 0 ∉ W)
    (V : W → FiniteLocallyFreeSheaf F.scheme) (A : InvertibleSheaf Y.over.left)
    {J : Type} [LinearOrder J] (degx : J → ℤ) (pos : J → ℕ)
    {ν : Type} [Fintype ν] [DecidableEq ν] (φ : Module.Basis ν ℂ (CohomologyRing F)) (deg : ν → ℕ)
    (fam : effectiveNumericalCurveClasses Y.over.hom → (J →₀ ℕ) →
      LocalizedBorelLoopCohomology (ComplexPoint Y.over) ℂ) : Prop :=
  letI : MulAction ℂˣ (ComplexPoint F.over) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint F.over))
  letI : ContinuousSMul ℂˣ (ComplexPoint F.over) :=
    trivialTorusAction_continuousSMul (ComplexPoint F.over)
  let ω := energyOnEffectiveNumericalClasses Y.over.hom A
  ∃ (hi : ∀ (t : ℂˣ) (q : ComplexPoint F.over),
      Point.continuousMap i (t • q) = t • Point.continuousMap i q)
    (e : effectiveNumericalCurveClasses Y.over.hom → (J →₀ ℕ) →
      LaurentSeries (LaurentPolynomial (CohomologyRing F)))
    (f : ∀ n, QRR.EulerLoopStage ω degx pos (CohomologyRing F) n),
    (∀ d m, CenterInverseLambdaExpansion (ComplexPoint F.over)
      (localizedBorelPullback (Point.continuousMap i) hi (fam d m)) (e d m)) ∧
    HasInverseLambdaStageCoefficients ω degx pos e f ∧
    IsInverseEulerTwistedConePoint F hW V (novikovDegree Y) ω degx pos
      (numericalInclusionPushforward i.left (Over.w i)) φ deg f

end HodgeAtoms

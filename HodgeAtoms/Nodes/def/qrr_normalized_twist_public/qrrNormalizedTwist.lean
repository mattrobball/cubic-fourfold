module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».qrr_normalized_twist.j_membership
import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».qrr_normalized_twist

public noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicTopology TauCeti.AlgebraicGeometry
open scoped DirectSum TensorProduct

namespace HodgeAtoms

open QRR
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
  (effectiveNumericalCurveClasses energyOnEffectiveNumericalClasses)


/-- The normalized twist of a smooth projective complex variety `F` by a vector bundle
`V = ⨁_α V_α`, graded by the finite set `W` of nonzero integers `α`, over the admissible completion
of `F` for the ample invertible sheaf `𝒜` and the formal parameters `x_j`: the class `c(V)`, the
twisted correlators with coefficients, the twisted pairing, the twisted J-function and the QRR
operator `Δ_V`. -/
@[blueprint "def.qrr_normalized_twist"]
def qrrNormalizedTwist (F : SmoothProjectiveComplexVariety)
    (𝒜 : InvertibleSheaf F.over.left) (h𝒜 : IsAmple F.over.left 𝒜)
    {J : Type} [LinearOrder J] (pos : J → ℕ) (hpos : StrictMono pos) (degx : J → ℤ)
    (W : Finset ℤ) (hW : 0 ∉ W) (V : W → FiniteLocallyFreeSheaf F.scheme) :
    NormalizedTwist F 𝒜 h𝒜 pos hpos degx where
  chernTwist := twistCohomologyClass F hW V 1
  correlator φ deg _ n _ d t k := stageCorrelator (novikovDegree F) (energyOnEffectiveNumericalClasses F.over.hom 𝒜) degx pos
    (twistedCorrelators F hW V) φ deg n d t k
  pairing := twistedPairing F hW V
  jFunction φ deg hφ t := jFunction F 𝒜 h𝒜 pos hpos degx hW V φ deg hφ t
  operator := variableQrrOperator F 𝒜 pos degx hW V

end HodgeAtoms

module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeConjecture.Lemmas.AlgebraicGeometry.Cycle.Component.NormalCoordinates
public import TauCeti.Geometry.Manifold.SmoothEmbedding.NormalSpace.VectorBundle.Basic
public import HodgeAtoms.Nodes.«def».iritani.borel_trivial_action_localized_equiv_public.trivialActionLocalizedHom
public import HodgeAtoms.Nodes.«def».iritani.master_borel_restriction
public import HodgeAtoms.Nodes.«def».iritani.master_normal_chern_factors
public import HodgeAtoms.Nodes.«def».iritani.master_normal_chern_factors_public.localizedZ
public import HodgeAtoms.Nodes.«def».iritani.master_normal_grothendieck_chern_public.masterExceptionalDivisorClass

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial
open scoped AlgebraicGeometry BigOperators TensorProduct Manifold ContDiff

namespace HodgeAtoms

set_option quotPrecheck false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "Pline" => Over.mk (ProjectiveSpace.toBase (Fin 2) S)
local notation "Bl[" X "," I "]" => Over.mk ((I).blowUpπ ≫ (X).hom)



/-- Embed an ordinary cohomology class of a trivial `ℂˣ`-space `F` into `H^*_{T×ℂˣ}(F)_loc`. -/
def embedOrdinaryToLocalized (F : Type) [TopologicalSpace F] :
    letI : MulAction ℂˣ F := Action.instMulAction (Action.trivial (V := Type) ℂˣ F)
    letI : ContinuousSMul ℂˣ F := trivialTorusAction_continuousSMul F
    OrdinaryCohomologyRing F ℂ →ₐ[ℂ] LocalizedBorelLoopCohomology F ℂ :=
  letI : MulAction ℂˣ F := Action.instMulAction (Action.trivial (V := Type) ℂˣ F)
  letI : ContinuousSMul ℂˣ F := private_decl% (trivialTorusAction_continuousSMul F)
  ((trivialActionLocalizedHom F (fun _ _ => rfl)).restrictScalars ℂ).comp
    (Algebra.TensorProduct.includeRight (R := ℂ) (A := HomogeneousParameterLocalization ℂ)
      (B := OrdinaryCohomologyRing F ℂ))


/-- For a topological space `F` (with trivial `ℂˣ`-action), a rank `r : ℕ`, a family of ordinary
complex cohomology classes `ch : Fin (r + 1) → OrdinaryCohomologyRing F ℂ` (such as the Chern
classes `c_0(E), …, c_r(E)` of a rank-`r` complex vector bundle `E` over `F`), and an integer `c`,
the weight-`-1` Chern polynomial factor `∑_{i=0}^r ch_i (-λ + c z)^{r - i}` in
`LocalizedBorelLoopCohomology F ℂ`. -/
def masterNormalFactorZNeg
    (F : Type) [TopologicalSpace F]
    (r : ℕ)
    (ch : Fin (r + 1) → OrdinaryCohomologyRing F ℂ)
    (c : ℤ) :
    letI : MulAction ℂˣ F :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ F)
    letI : ContinuousSMul ℂˣ F :=
      trivialTorusAction_continuousSMul F
    LocalizedBorelLoopCohomology F ℂ :=
  letI : MulAction ℂˣ F :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ F)
  letI : ContinuousSMul ℂˣ F :=
    trivialTorusAction_continuousSMul F
  let t := -(localizedLambda F) + (c : ℂ) • localizedZ F
  ∑ i : Fin (r + 1),
    embedOrdinaryToLocalized F (ch i) * t ^ (r - i.1)


/-- The normal-bundle Chern factor `-[D] + λ + c z` on `X̃` (weight `+1`, normal line `O_{X̃}(-D)`). -/
def masterNormalFactorXt
    (X : Over S) (I : X.left.IdealSheafData)
    {model : Σ G : Grp (Over S), ModObj G.X Pline}
    (g : degenerationGeometry X I model)
    (c : ℤ) :
    letI : MulAction ℂˣ (ComplexPoint Bl[X,I]) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Bl[X,I]))
    letI : ContinuousSMul ℂˣ (ComplexPoint Bl[X,I]) :=
      trivialTorusAction_continuousSMul (ComplexPoint Bl[X,I])
    LocalizedBorelLoopCohomology (ComplexPoint Bl[X,I]) ℂ :=
  letI : MulAction ℂˣ (ComplexPoint Bl[X,I]) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Bl[X,I]))
  letI : ContinuousSMul ℂˣ (ComplexPoint Bl[X,I]) :=
    trivialTorusAction_continuousSMul (ComplexPoint Bl[X,I])
  let D : OrdinaryCohomologyRing (ComplexPoint Bl[X,I]) ℂ :=
    DirectSum.of (fun k : ℕ => ((TopCat.of (ComplexPoint Bl[X,I])).singularCohomology
      (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) k : Type)) 2
      (masterExceptionalDivisorClass X I g)
  (0 : LocalizedBorelLoopCohomology (ComplexPoint Bl[X,I]) ℂ) -
    embedOrdinaryToLocalized (ComplexPoint Bl[X,I]) D +
    localizedLambda (ComplexPoint Bl[X,I]) + (c : ℂ) • localizedZ (ComplexPoint Bl[X,I])


end HodgeAtoms

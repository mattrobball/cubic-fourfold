module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_borel_localization_bijective
public import HodgeAtoms.Nodes.«def».iritani.master_blowup_stable_map_target
public import HodgeAtoms.Nodes.«def».iritani.master_normal_chern_factors
public import HodgeAtoms.Nodes.«def».iritani.master_normal_chern_factors_public.localizedZ
import HodgeAtoms.Nodes.«def».iritani.master_normal_chern_factors.api
import HodgeAtoms.Nodes.«def».iritani.master_normal_chern_factors_public.localizedZ.api

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open scoped MonObj

namespace HodgeAtoms

set_option quotPrecheck false
set_option cleanup.letToHave false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "Bl[" X "," I "]" => Over.mk ((I).blowUpπ ≫ (X).hom)
local notation "W[" X "," I "]" => masterBlowup X I

/-- Restriction to the three fixed components of a product of `θ z + P` with a class `y`: the loop
parameter `z` restricts to `z`, so the restriction is computed from the restrictions of `P` and
`y`. The equivariant parameter `λ` also restricts to `λ`. -/
@[blueprint "master_borel_restriction_parameters"]
theorem masterBorelRestrictionHom_affine_mul
    (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (g : degenerationGeometry X.over I ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    :
    letI : IsProjective (W[X.over,I]).hom :=
      (masterBlowupStableMapTarget X I).2.2
    letI : ModObj (T).X W[X.over,I] := g.action
    letI : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint W[X.over,I]) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over S))
    letI : MulAction ℂˣ (ComplexPoint W[X.over,I]) :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
    letI : ContinuousSMul ℂˣ (ComplexPoint W[X.over,I]) := complexPoint_continuousSMul W[X.over,I]
    let FX := ComplexPoint X.over
    let Ft := ComplexPoint Bl[X.over,I]
    let FZ := ComplexPoint (Over.mk (I.subschemeι ≫ X.over.hom))
    letI : MulAction ℂˣ FX := Action.instMulAction (Action.trivial (V := Type) ℂˣ FX)
    letI : ContinuousSMul ℂˣ FX := trivialTorusAction_continuousSMul FX
    letI : MulAction ℂˣ Ft := Action.instMulAction (Action.trivial (V := Type) ℂˣ Ft)
    letI : ContinuousSMul ℂˣ Ft := trivialTorusAction_continuousSMul Ft
    letI : MulAction ℂˣ FZ := Action.instMulAction (Action.trivial (V := Type) ℂˣ FZ)
    letI : ContinuousSMul ℂˣ FZ := trivialTorusAction_continuousSMul FZ
    let restriction := masterBorelRestrictionHom X.over I g
    restriction (localizedLambda (ComplexPoint W[X.over,I])) =
        (localizedLambda FX, localizedLambda FZ, localizedLambda Ft) ∧
      ∀ (θ : ℂ) (P y : LocalizedBorelLoopCohomology (ComplexPoint W[X.over,I]) ℂ),
        restriction ((θ • localizedZ (ComplexPoint W[X.over,I]) + P) * y) =
          ((θ • localizedZ FX + (restriction P).1) * (restriction y).1,
            (θ • localizedZ FZ + (restriction P).2.1) * (restriction y).2.1,
            (θ • localizedZ Ft + (restriction P).2.2) * (restriction y).2.2) := by
  letI : IsProjective (W[X.over,I]).hom :=
    (masterBlowupStableMapTarget X I).2.2
  letI : ModObj (T).X W[X.over,I] := g.action
  letI : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint W[X.over,I]) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  letI : MulAction ℂˣ (ComplexPoint W[X.over,I]) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  letI : ContinuousSMul ℂˣ (ComplexPoint W[X.over,I]) := complexPoint_continuousSMul W[X.over,I]
  let FX := ComplexPoint X.over
  let Ft := ComplexPoint Bl[X.over,I]
  let FZ := ComplexPoint (Over.mk (I.subschemeι ≫ X.over.hom))
  letI : MulAction ℂˣ FX := Action.instMulAction (Action.trivial (V := Type) ℂˣ FX)
  letI : ContinuousSMul ℂˣ FX := trivialTorusAction_continuousSMul FX
  letI : MulAction ℂˣ Ft := Action.instMulAction (Action.trivial (V := Type) ℂˣ Ft)
  letI : ContinuousSMul ℂˣ Ft := trivialTorusAction_continuousSMul Ft
  letI : MulAction ℂˣ FZ := Action.instMulAction (Action.trivial (V := Type) ℂˣ FZ)
  letI : ContinuousSMul ℂˣ FZ := trivialTorusAction_continuousSMul FZ
  let restriction := masterBorelRestrictionHom X.over I g
  have hpar : ∀ p : MvPolynomial Bool ℂ,
      restriction (algebraMap (MvPolynomial Bool ℂ)
          (LocalizedBorelLoopCohomology (ComplexPoint W[X.over,I]) ℂ) p) =
        (algebraMap (MvPolynomial Bool ℂ) (LocalizedBorelLoopCohomology FX ℂ) p,
          algebraMap (MvPolynomial Bool ℂ) (LocalizedBorelLoopCohomology FZ ℂ) p,
          algebraMap (MvPolynomial Bool ℂ) (LocalizedBorelLoopCohomology Ft ℂ) p) := fun p =>
    (restriction.restrictScalars (MvPolynomial Bool ℂ)).commutes p
  refine ⟨?_, fun θ P y => ?_⟩
  · exact (congrArg restriction (localizedLambda_def _)).trans ((hpar _).trans
      (Prod.ext (localizedLambda_def FX).symm
        (Prod.ext (localizedLambda_def FZ).symm (localizedLambda_def Ft).symm)))
  · have hz : restriction (localizedZ (ComplexPoint W[X.over,I])) =
        (localizedZ FX, localizedZ FZ, localizedZ Ft) :=
      (congrArg restriction (localizedZ_def _)).trans ((hpar _).trans
        (Prod.ext (localizedZ_def FX).symm
          (Prod.ext (localizedZ_def FZ).symm (localizedZ_def Ft).symm)))
    have hsmul : restriction (θ • localizedZ (ComplexPoint W[X.over,I])) =
        θ • restriction (localizedZ (ComplexPoint W[X.over,I])) :=
      restriction.toLinearMap.map_smul_of_tower θ _
    refine (map_mul restriction _ _).trans ?_
    have hsum : restriction (θ • localizedZ (ComplexPoint W[X.over,I]) + P) =
        θ • (localizedZ FX, localizedZ FZ, localizedZ Ft) + restriction P :=
      (map_add restriction _ _).trans (congrArg (· + restriction P)
        (hsmul.trans (congrArg (θ • ·) hz)))
    exact congrArg (· * restriction y) hsum

end HodgeAtoms

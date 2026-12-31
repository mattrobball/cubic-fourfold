module

public import HodgeAtoms.Nodes.«def».iritani.master_borel_restriction_public.masterBorelRestriction
import all HodgeAtoms.Nodes.«def».iritani.master_borel_restriction_public.masterBorelRestriction

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory
open scoped AlgebraicGeometry MonObj

namespace HodgeAtoms

set_option quotPrecheck false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "Z[" X "," I "]" => Over.mk ((I).subschemeι ≫ (X).hom)
local notation "Bl[" X "," I "]" => Over.mk ((I).blowUpπ ≫ (X).hom)
local notation "W[" X "," I "]" => masterBlowup X I

/-- Evaluate the three fixed-component projections of `masterBorelRestriction` as the
corresponding Borel cohomology ring pullbacks. -/
theorem masterBorelRestriction_apply
    {R : Type} [CommRing R]
    (X : Over S) (I : X.left.IdealSheafData)
    (g : degenerationGeometry X I ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩) :
    letI : ModObj (Grp.X T) W[X,I] := g.action
    letI : MulAction (𝟙_ (Over S) ⟶ Grp.X T) (ComplexPoint W[X,I]) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over S))
    letI : MulAction ℂˣ (ComplexPoint W[X,I]) :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
    letI : ContinuousSMul ℂˣ (ComplexPoint W[X,I]) := complexPoint_continuousSMul W[X,I]
    letI : MulAction ℂˣ (ComplexPoint X) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint X))
    letI : ContinuousSMul ℂˣ (ComplexPoint X) := trivialTorusAction_continuousSMul (ComplexPoint X)
    letI : MulAction ℂˣ (ComplexPoint Z[X,I]) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Z[X,I]))
    letI : ContinuousSMul ℂˣ (ComplexPoint Z[X,I]) :=
      trivialTorusAction_continuousSMul (ComplexPoint Z[X,I])
    letI : MulAction ℂˣ (ComplexPoint Bl[X,I]) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Bl[X,I]))
    letI : ContinuousSMul ℂˣ (ComplexPoint Bl[X,I]) :=
      trivialTorusAction_continuousSMul (ComplexPoint Bl[X,I])
    let hX : ∀ (t : ℂˣ) (x : ComplexPoint X),
        Point.continuousMap g.infinityComponent (t • x) =
          t • Point.continuousMap g.infinityComponent x :=
      masterFixedInclusion_equivariant g (coprod.inl ≫ coprod.inl)
        (iF := g.infinityComponent) (by simp)
    let hZ : ∀ (t : ℂˣ) (z : ComplexPoint Z[X,I]),
        Point.continuousMap g.centerComponent (t • z) =
          t • Point.continuousMap g.centerComponent z :=
      masterFixedInclusion_equivariant g coprod.inr (iF := g.centerComponent) (by simp)
    let hXt : ∀ (t : ℂˣ) (xt : ComplexPoint Bl[X,I]),
        Point.continuousMap g.special (t • xt) = t • Point.continuousMap g.special xt :=
      masterFixedInclusion_equivariant g (coprod.inr ≫ coprod.inl)
        (iF := g.special) (by simp)
    ∀ v : BorelCohomologyRing (ComplexPoint W[X,I]) R,
      masterBorelRestriction (R := R) X I g v =
        (borelCohomologyRingPullback (R := R) (Point.continuousMap g.infinityComponent) hX v,
         borelCohomologyRingPullback (R := R) (Point.continuousMap g.centerComponent) hZ v,
         borelCohomologyRingPullback (R := R) (Point.continuousMap g.special) hXt v) := by
  dsimp only
  intro v
  rfl

end HodgeAtoms

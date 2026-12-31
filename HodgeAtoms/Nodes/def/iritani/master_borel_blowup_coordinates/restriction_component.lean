module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_borel_restriction_public.masterBorelRestriction
import HodgeAtoms.Nodes.«def».iritani.master_borel_restriction_public.masterBorelRestriction.api
import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring.api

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

/-- The special component of `masterBorelRestriction` is degreewise Borel restriction
along the special inclusion. -/
theorem masterBorelRestriction_special_component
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
    let hXt : ∀ (t : ℂˣ) (xt : ComplexPoint Bl[X,I]),
        Point.continuousMap g.special (t • xt) = t • Point.continuousMap g.special xt :=
      masterFixedInclusion_equivariant g (coprod.inr ≫ coprod.inl)
        (iF := g.special) (by simp)
    ∀ (v : BorelCohomologyRing (ComplexPoint W[X,I]) ℂ) (k : ℕ),
      ((masterBorelRestriction (R := ℂ) X I g v).2.2) k =
        (borelRestriction (ModuleCat.of ℂ ℂ) (Point.continuousMap g.special) hXt k).hom (v k) := by
  letI : ModObj (Grp.X T) W[X,I] := g.action
  letI : MulAction (𝟙_ (Over S) ⟶ Grp.X T) (ComplexPoint W[X,I]) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  letI : MulAction ℂˣ (ComplexPoint W[X,I]) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  letI := complexPoint_continuousSMul W[X,I]
  letI : MulAction ℂˣ (ComplexPoint X) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint X))
  letI := trivialTorusAction_continuousSMul (ComplexPoint X)
  letI : MulAction ℂˣ (ComplexPoint Z[X,I]) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Z[X,I]))
  letI := trivialTorusAction_continuousSMul (ComplexPoint Z[X,I])
  letI : MulAction ℂˣ (ComplexPoint Bl[X,I]) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Bl[X,I]))
  letI := trivialTorusAction_continuousSMul (ComplexPoint Bl[X,I])
  have hXt : ∀ (t : ℂˣ) (xt : ComplexPoint Bl[X,I]),
      Point.continuousMap g.special (t • xt) = t • Point.continuousMap g.special xt :=
    masterFixedInclusion_equivariant g (coprod.inr ≫ coprod.inl)
      (iF := g.special) (by simp)
  dsimp only
  intro v k
  induction v using DirectSum.induction_on with
  | zero => simp
  | of j ξ =>
      have h1 := congrArg (fun x => x.2.2) (masterBorelRestriction_apply X I g
        (DirectSum.of _ j ξ))
      rw [h1]
      change (borelCohomologyRingPullback (R := ℂ) (Point.continuousMap g.special) hXt
        (DirectSum.of _ j ξ)) k = _
      rw [← DirectSum.lof_eq_of (R := ℂ), borelCohomologyRingPullback_apply_of]
      by_cases hjk : j = k
      · subst k
        rw [DirectSum.lof_eq_of, DirectSum.of_eq_same, DirectSum.lof_eq_of,
          DirectSum.of_eq_same]
      · rw [DirectSum.lof_eq_of, DirectSum.of_eq_of_ne _ _ _ (Ne.symm hjk),
          DirectSum.lof_eq_of, DirectSum.of_eq_of_ne _ _ _ (Ne.symm hjk)]
        simp
  | add x y hx hy =>
      rw [map_add]
      change ((masterBorelRestriction (R := ℂ) X I g x).2.2 +
          (masterBorelRestriction (R := ℂ) X I g y).2.2) k = _
      rw [DFinsupp.add_apply, hx, hy, DFinsupp.add_apply, map_add]

end HodgeAtoms

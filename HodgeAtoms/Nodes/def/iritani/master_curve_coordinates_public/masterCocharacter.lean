module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.«def».iritani.master_curve_coordinate_equiv
public import Mathlib.Data.Int.Basic
public import HodgeAtoms.Nodes.«def».iritani.master_curve_coordinate_carrier
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing_public.oneCyclePairing
public import HodgeAtoms.Nodes.«def».iritani.master_equivariant_numerical_group_public.borelGeneratedCurveSubgroup
public import TauCeti.AlgebraicGeometry.LineBundle.Monoidal

namespace HodgeAtoms

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open scoped AlgebraicGeometry MonObj
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry

open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group

universe u

set_option quotPrecheck false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "W[" X "," I "]" => masterBlowup X I

@[expose] public noncomputable section

/-- Projection onto the cocharacter coordinate `m`. -/
def masterCocharacter {N1 : Type u} (β : MasterCurveCoordinate N1) : ℤ :=
  β.cocharacter





end

public noncomputable section

/-- The coordinate isomorphism `N_1^T(W) ≃+ N_1(X) × ℤ × ℤ × ℤ` from the actual equivariant
numerical curve group `EquivariantNumericalCurveGroup W[X,I]` (quotient of the Borel-generated
group by the common kernel of equivariant divisor pairings) to `MasterCurveCoordinate N_1(X)`,
where `N_1(X)` is the numerical curve group of `X`. The existence theorem prescribes
the divisor degrees and projected numerical class on fibre curves and the two
linearization weights and zero projected numerical class on fixed-point sections.
The weight-one pairing determines the cocharacter on the whole quotient. -/
@[blueprint "master_curve_coordinates"]
def masterCurveCoordinates
    (X : Over S) [AlgebraicGeometry.IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (I : X.left.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme]
    [Smooth (I.subschemeι ≫ X.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (hcodim : ∀ z : I.subscheme, ∃ m : ℕ,
      (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X I ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩) :
    letI : ModObj (Grp.X T) W[X,I] := g.action
    letI : MulAction (𝟙_ (Over S) ⟶ Grp.X T) (ComplexPoint W[X,I]) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over S))
    letI : MulAction ℂˣ (ComplexPoint W[X,I]) :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
    letI : ContinuousSMul ℂˣ (ComplexPoint W[X,I]) := complexPoint_continuousSMul W[X,I]
    EquivariantNumericalCurveGroup W[X,I] ≃+
      MasterCurveCoordinate (oneCycleGroup X.left ⧸
        (⨅ L : InvertibleSheaf X.left, (oneCyclePairing X.hom L).ker)) :=
  (Classical.choose (master_curve_coordinate_equiv X I r hr hcodim g)).trans
    (MasterCurveCoordinate.prodAddEquiv _).symm

end

end HodgeAtoms

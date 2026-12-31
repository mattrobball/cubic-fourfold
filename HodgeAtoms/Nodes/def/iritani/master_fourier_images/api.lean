module

public import HodgeAtoms.Nodes.«def».iritani.master_fourier_images
import all HodgeAtoms.Nodes.«def».iritani.master_fourier_images
public import HodgeAtoms.Nodes.«def».iritani.master_blowup.curve_equiv
public import HodgeAtoms.Nodes.«def».iritani.center_inverse_lambda_expansion
public import HodgeAtoms.Nodes.«def».iritani.master_center_chern_gaussian
public import HodgeAtoms.Nodes.«def».iritani.fixed_divisor_fourier_image
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.center_maps.finite_pushforward_fibers.numerical_inclusion_pushforward
import HodgeAtoms.Blueprint.Attr

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open scoped MonObj BigOperators
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group

namespace HodgeAtoms

set_option quotPrecheck false
set_option cleanup.letToHave false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "Bl[" X "," I "]" => Over.mk ((I).blowUpπ ≫ (X).hom)
local notation "W[" X "," I "]" => masterBlowup X I
local notation "N₁[" X "]" => oneCycleGroup (X).left ⧸
  (⨅ L : InvertibleSheaf (X).left, (oneCyclePairing (X).hom L).ker)

open scoped Classical in
/-- The defining equation of `MasterFourierImages`: chamber images by
`FixedDivisorFourierImage`, and the center images by the Chern-Gaussian of the
inverse-`λ` expansions of the center restrictions, summed over matching lattice
coordinates. -/
theorem masterFourierImages_def (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (codimension : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X.over I ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    (M : Type) :
    MasterFourierImages X I r hr codimension g M =
    letI : IsProjective (W[X.over,I]).hom :=
      (masterBlowupStableMapTarget X I).2.2
    letI : ModObj (T).X W[X.over,I] := g.action
    letI : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint W[X.over,I]) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over S))
    letI : MulAction ℂˣ (ComplexPoint W[X.over,I]) :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
    letI : ContinuousSMul ℂˣ (ComplexPoint W[X.over,I]) := complexPoint_continuousSMul W[X.over,I]
    let D := effectiveNumericalCurveClasses (W[X.over,I]).hom
    let Λ := N₁[X.over] × (Fin 3 → ℤ)
    let lat := equivariantCurveLattice ℂ X.over I r hr codimension _ g
    let coord (d : D) : Λ := lat.1.2.1 (masterBlowupCurveEquiv X.over I d.val)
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
    let dexc : OrdinaryCohomologyRing Ft ℂ := DirectSum.of _ 2 (masterExceptionalDivisorClass X.over I g)
    fun f bx bt cz => ∃ exceptional : Subalgebra.center ℂ (LaurentPolynomial (OrdinaryCohomologyRing Ft ℂ)),
      exceptional.val = LaurentPolynomial.C dexc ∧
      FixedDivisorFourierImage FX coord (0, ![-1, 0, 1]) true 0 (masterNormalFactorX X.over)
        (fun d m => (restriction (f d m)).1) bx ∧
      FixedDivisorFourierImage Ft coord (0, ![0, 0, 1]) false exceptional (masterNormalFactorXt X.over I g)
        (fun d m => (restriction (f d m)).2.2) bt ∧
      ∃ series : D → M → LaurentSeries (LaurentPolynomial (OrdinaryCohomologyRing FZ ℂ)),
        (∀ d m, CenterInverseLambdaExpansion FZ (restriction (f d m)).2.1 (series d m)) ∧
        ∀ j (l : Λ × ℤ) m z,
          let term (d : D) := if coord d = l.1 then
            ((masterCenterChernGaussian X I r hr codimension j (series d m)).coeff l.2).coeff z else 0
          (Function.support term).Finite ∧ cz j l m z = ∑ᶠ d, term d := by
  rfl

end HodgeAtoms

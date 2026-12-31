module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_blowup
public import HodgeAtoms.Nodes.«def».iritani.master_borel_tangent_coefficient
public import HodgeAtoms.Nodes.«def».iritani.fixed_divisor_borel_partial_fractions
import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.«def».iritani.master_borel_tangent_coefficient.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_divisor_formal_matching.base_fixed_divisor_shifted_pole_module.geometric_poles
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.is_virtual_fundamental_class
public import HodgeAtoms.Nodes.«def».iritani.master_borel_localization_bijective
public import HodgeAtoms.Nodes.«def».iritani.master_normal_chern_factors_public.masterNormalFactorX
public import Mathlib.Analysis.CStarAlgebra.ContinuousMap
public import Mathlib.CategoryTheory.MarkovCategory.Basic
public import Mathlib.Data.PNat.Find
public import Mathlib.Data.PNat.Interval
public import Mathlib.Data.Sigma.Interval
public import Mathlib.Order.SuccPred.PNat
public import Mathlib.Topology.ContinuousMap.LocallyConvex
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace
public import Mathlib.Topology.Instances.PNat
public import Mathlib.Topology.MetricSpace.Ultra.ContinuousMaps
public import Mathlib.Topology.Metrizable.ContinuousMap

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory
open scoped MonObj

open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes

namespace HodgeAtoms

set_option quotPrecheck false
set_option cleanup.letToHave false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "Pline" => Over.mk (ProjectiveSpace.toBase (Fin 2) S)
local notation "C[" X "," I "]" => masterBlowupCentre X I
local notation "Bl[" X "," I "]" => Over.mk ((I).blowUpπ ≫ (X).hom)
local notation "W[" X "," I "]" => masterBlowup X I

/-- The base fixed restriction of each geometric tangent coefficient has
finite partial fractions with the positive base poles at λ = kz. -/
@[blueprint "ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_divisor_formal_matching.base_fixed_divisor_shifted_pole_module"]
theorem baseFixedDivisorShiftedPoleExpansion (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (_hr : 2 ≤ r)
    (_codimension : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X.over I ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩) :
    letI : IsProjective (W[X.over,I]).hom := (masterBlowupStableMapTarget X I).2.2
    letI : ModObj (T).X W[X.over,I] := g.action
    letI : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint W[X.over,I]) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over S))
    letI : MulAction ℂˣ (ComplexPoint W[X.over,I]) :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
    letI : ContinuousSMul ℂˣ (ComplexPoint W[X.over,I]) := complexPoint_continuousSMul W[X.over,I]
    letI : MulAction ℂˣ (ComplexPoint X.over) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint X.over))
    letI : ContinuousSMul ℂˣ (ComplexPoint X.over) := trivialTorusAction_continuousSMul (ComplexPoint X.over)
    ∀ (d : effectiveNumericalCurveClasses (W[X.over,I]).hom)
      (f : LocalizedBorelLoopCohomology (ComplexPoint W[X.over,I]) ℂ),
      MasterBorelTangentCoefficient X I g d f →
      FixedDivisorBorelPartialFractions (ComplexPoint X.over)
        (fun k => -masterNormalFactorX X.over (k.val : ℤ)) ((masterBorelRestrictionHom X.over I g f).1) := by
  intro d f hf
  exact base_poles_of_geometric_tangent X I r _hr _codimension g d f
    ((masterBorelTangentCoefficient_iff_geometricBorelTangentCoefficient X I g d f).mp hf)

end HodgeAtoms

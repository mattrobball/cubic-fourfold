module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_blowup
public import HodgeAtoms.Nodes.«def».iritani.master_borel_tangent_coefficient
public import HodgeAtoms.Nodes.«def».iritani.fixed_divisor_shifted_kirwan_matching
import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.«def».iritani.fixed_divisor_shifted_kirwan_matching.of_partial_fractions
import HodgeAtoms.Nodes.«def».iritani.master_normal_chern_factors_public.masterNormalFactors_central_and_isUnit
import HodgeAtoms.Nodes.«def».iritani.master_normal_chern_factors_public.master_exceptional_class_nilpotent
import HodgeAtoms.Nodes.«def».iritani.master_normal_chern_factors_public.masterNormalFactorX.api
import HodgeAtoms.Nodes.«def».iritani.master_normal_chern_factors_public.embedOrdinaryToLocalized.api
import HodgeAtoms.Nodes.«def».iritani.fixed_divisor_borel_laurent_evaluation.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_divisor_formal_matching.base_fixed_divisor_shifted_pole_module
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_divisor_formal_matching.blowup_fixed_divisor_shifted_pole_module
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.is_virtual_fundamental_class
public import HodgeAtoms.Nodes.«def».iritani.master_borel_localization_bijective
public import HodgeAtoms.Nodes.«def».iritani.master_normal_chern_factors_public.masterNormalFactorX
public import Mathlib.AlgebraicTopology.SimplicialSet.HoFunctorMonoidal
public import Mathlib.Analysis.CStarAlgebra.ContinuousMap
public import Mathlib.CategoryTheory.MarkovCategory.Basic
public import Mathlib.Data.Sigma.Interval
public import Mathlib.Topology.ContinuousMap.LocallyConvex
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace
public import Mathlib.Topology.MetricSpace.Ultra.ContinuousMaps
public import Mathlib.Topology.Metrizable.ContinuousMap
public import Other.AlgebraicGeometry.ComplexPoint.ProjectiveConnected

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

/-- On each actual tangent coefficient of the master space, the two fixed
divisors have the regular shifted Kirwan values and opposite-chamber
stationary expansions of their geometric pole presentations. -/
@[blueprint "ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_divisor_formal_matching.geometric_application"]
theorem masterGeometricFixedDivisorFormalMatching (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (codimension : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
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
    let F := ComplexPoint Bl[X.over,I]
    letI : MulAction ℂˣ F := Action.instMulAction (Action.trivial (V := Type) ℂˣ F)
    letI : ContinuousSMul ℂˣ F := trivialTorusAction_continuousSMul F
    let A := LaurentPolynomial (OrdinaryCohomologyRing F ℂ)
    let D : OrdinaryCohomologyRing F ℂ := DirectSum.of _ 2 (masterExceptionalDivisorClass X.over I g)
    ∃ E : {b : Subalgebra.center ℂ A // IsNilpotent b}, E.val.val = LaurentPolynomial.C D ∧
      ∀ (d : effectiveNumericalCurveClasses (W[X.over,I]).hom)
        (f : LocalizedBorelLoopCohomology (ComplexPoint W[X.over,I]) ℂ),
        MasterBorelTangentCoefficient X I g d f →
        let restrict := masterBorelRestrictionHom X.over I g f
        FixedDivisorShiftedKirwanMatching (ComplexPoint X.over) none
          (masterNormalFactorX X.over) restrict.1 ∧
        FixedDivisorShiftedKirwanMatching F (some E)
          (masterNormalFactorXt X.over I g) restrict.2.2 := by
  intro F A D
  let : MulAction ℂˣ F := Action.instMulAction (Action.trivial (V := Type) ℂˣ F)
  let : ContinuousSMul ℂˣ F := trivialTorusAction_continuousSMul F
  -- the exceptional class is a central nilpotent constant
  obtain ⟨hD_center, hD_nil⟩ :
      (∀ y : OrdinaryCohomologyRing F ℂ, y * D = D * y) ∧ IsNilpotent D :=
    masterExceptionalClass_central_nilpotent X.over I g
  have hc : (LaurentPolynomial.C D : A) ∈ Subalgebra.center ℂ A := by
    refine Subalgebra.mem_center_iff.mpr fun x => ?_
    induction x using LaurentPolynomial.induction_on' with
    | add p q hp hq => rw [add_mul, mul_add, hp, hq]
    | C_mul_T n a =>
      rw [mul_assoc, (LaurentPolynomial.commute_T n (LaurentPolynomial.C D)).eq, ← mul_assoc,
        ← map_mul, hD_center a, map_mul, mul_assoc]
  have hn : IsNilpotent (⟨LaurentPolynomial.C D, hc⟩ : Subalgebra.center ℂ A) := by
    obtain ⟨N, hN⟩ := hD_nil.map (LaurentPolynomial.C : OrdinaryCohomologyRing F ℂ →+* A)
    exact ⟨N, Subtype.ext (by simpa using hN)⟩
  refine ⟨⟨⟨LaurentPolynomial.C D, hc⟩, hn⟩, rfl, fun d f hf => ?_⟩
  intro restrict
  have hunit := fun c : ℤ => masterNormalFactors_central_and_isUnit X.over I r hr codimension g c
  refine ⟨?_, ?_⟩
  · refine fixedDivisorShiftedKirwanMatching_of_partialFractions (ComplexPoint X.over) none
      (masterNormalFactorX X.over) (fun c => (hunit c).1.2.unit) (fun _ => rfl) (fun c => ?_)
      restrict.1 (baseFixedDivisorShiftedPoleExpansion X I r hr codimension g d f hf)
    refine (masterNormalFactorX_def X.over c).trans ?_
    rw [zero_sub]
    rfl
  · refine fixedDivisorShiftedKirwanMatching_of_partialFractions F
      (some ⟨⟨LaurentPolynomial.C D, hc⟩, hn⟩) (masterNormalFactorXt X.over I g)
      (fun c => (hunit c).2.2.2.2.unit) (fun _ => rfl) (fun c => ?_)
      restrict.2.2 (blowupFixedDivisorShiftedPoleExpansion X I r hr codimension g d f hf)
    refine (embedOrdinaryToLocalized_spec.2.2 X.over I g c).trans ?_
    change -(embedOrdinaryToLocalized F D) + localizedLambda F + (c : ℂ) • localizedZ F =
      localizedLambda F - fixedDivisorBorelLaurentEvaluation F (LaurentPolynomial.C D) +
        (c : ℂ) • localizedZ F
    rw [(fixedDivisorBorelLaurentEvaluation_spec F).1, neg_add_eq_sub]

end HodgeAtoms

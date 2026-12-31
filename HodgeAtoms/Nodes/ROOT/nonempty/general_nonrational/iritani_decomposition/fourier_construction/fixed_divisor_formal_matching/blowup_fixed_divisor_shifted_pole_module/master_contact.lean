module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_borel_tangent_coefficient
public import HodgeAtoms.Nodes.«def».iritani.master_equivariant_target_public.masterTargetModObj
public import HodgeAtoms.Nodes.«def».iritani.master_equivariant_target_public.masterTargetMulAction
public import HodgeAtoms.Nodes.«def».iritani.master_equivariant_target_public.masterTarget_continuousSMul
public import HodgeAtoms.Nodes.«def».iritani.master_borel_support_gysin
public import HodgeAtoms.Nodes.«def».iritani.master_borel_localization_bijective
public import HodgeAtoms.Nodes.«def».iritani.master_normal_chern_factors_public.embedOrdinaryToLocalized
public import HodgeAtoms.Nodes.«def».iritani.fixed_divisor_borel_partial_fractions
public import HodgeAtoms.Nodes.«def».iritani.finite_borel_complex_gysin
import HodgeAtoms.Nodes.«def».iritani.master_borel_tangent_coefficient.api
import HodgeAtoms.Nodes.«def».iritani.master_borel_support_restrictions.special_clause
import HodgeAtoms.Nodes.«def».iritani.master_borel_support_gysin.api.api
import HodgeAtoms.Nodes.«def».iritani.finite_borel_complex_gysin.api
import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring.degree_two_central
import HodgeAtoms.Nodes.«def».iritani.master_borel_restriction_public.masterBorelRestriction.api
import HodgeAtoms.Nodes.«def».iritani.master_borel_localization_bijective.api
import HodgeAtoms.Nodes.«def».iritani.master_normal_chern_factors_public.master_exceptional_line_unit
import HodgeAtoms.Nodes.«def».iritani.master_normal_chern_factors_public.master_exceptional_class_nilpotent
import HodgeAtoms.Nodes.«def».iritani.master_normal_chern_factors_public.embedOrdinaryToLocalized.api
import HodgeAtoms.Nodes.«def».iritani.fixed_divisor_borel_laurent_evaluation.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_divisor_formal_matching.blowup_fixed_divisor_shifted_pole_module.geometric_tangent_poles
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_divisor_formal_matching.blowup_fixed_divisor_shifted_pole_module.uniform_contact

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory
open scoped MonObj
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes

namespace HodgeAtoms

/-- The codimension-one finite Borel pushforward of the unit is central. -/
theorem finiteBorelComplexGysin_one_commute
    {D Y : Type} [TopologicalSpace D] [MulAction ℂˣ D] [ContinuousSMul ℂˣ D]
    [TopologicalSpace Y] [MulAction ℂˣ Y] [ContinuousSMul ℂˣ Y]
    (d : ℕ) [ChartedSpace (Fin d → ℂ) D] [ChartedSpace (Fin (d + 1) → ℂ) Y]
    (f : C(D, Y)) (hf : ∀ (t : ℂˣ) (x : D), f (t • x) = t • f x)
    (hD : BorelStageComplexManifolds D d) (hY : BorelStageComplexManifolds Y (d + 1))
    (x : BorelCohomologyRing Y ℂ) :
    Commute (finiteBorelComplexGysin (R := ℂ) d (d + 1) (Nat.le_succ d) f hf hD hY 1) x := by
  apply borelCohomologyRing_degree_two_central Y ℂ _ x
  intro q hq
  rw [finiteBorelComplexGysin_one_apply_of_stage d f hf hD hY 2 (by omega)]
  exact DirectSum.of_eq_of_ne _ _ _ hq

set_option quotPrecheck false
local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "T'" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))
local notation "Bl[" X "," I "]" => Over.mk ((I).blowUpπ ≫ (X).hom)

/-- Reduce the master-space pole assertion to a uniform relation for the last
mark, using the supported Gysin image of the unit for the divisor insertion. -/
theorem blowupFixedDivisorShiftedPoleExpansion_of_contact
    (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (codim : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X.over I ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩) :
    let W := masterEquivariantTarget X I
    letI : ModObj (T').X W.over := masterTargetModObj g
    letI : MulAction ℂˣ (ComplexPoint W.over) := masterTargetMulAction g
    letI : ContinuousSMul ℂˣ (ComplexPoint W.over) := masterTarget_continuousSMul g
    let F := ComplexPoint Bl[X.over,I]
    letI : MulAction ℂˣ F := Action.instMulAction (Action.trivial (V := Type) ℂˣ F)
    letI : ContinuousSMul ℂˣ F := trivialTorusAction_continuousSMul F
    let E : BorelCohomologyRing (ComplexPoint W.over) ℂ := (masterBorelSupportGysin (R := ℂ) X.over I r hr codim g).1 1
    let H := BorelCohomologyRing (ComplexPoint W.over) ℂ
    let Δ := effectiveNumericalCurveClasses W.structureMap
    letI : Module (Polynomial ℂ) H := Module.compHom H (Polynomial.aeval (R := ℂ)
      (borelLambda (ComplexPoint W.over) ℂ)).toRingHom
    (∀ (B : H ≃ₗ[Polynomial ℂ] Module.Dual (Polynomial ℂ) H)
      (cor : Δ → ℕ → List H → Module.Dual (Polynomial ℂ) H),
      GeometricBorelFundamentalSolutionInputs W B cor →
      ∀ (d' : Δ) (n : ℕ), ∃ m e : ℕ, ∀ xs : List H, xs.length = n → ∀ (q : ℕ) (b : H),
      (((List.range m).map (fun k => Polynomial.C E + (k + 1) • Polynomial.X)).prod *
        Polynomial.X ^ e).sum
        (fun j c => cor d' (q + j) xs (E * c * b)) = 0) →
    ∀ d v, MasterBorelTangentCoefficient X I g d v →
      FixedDivisorBorelPartialFractions F (fun k => masterNormalFactorXt X.over I g (k.val : ℤ))
        ((masterBorelRestrictionHom X.over I g v).2.2) := by
  let W := masterEquivariantTarget X I
  let : ModObj (T').X W.over := masterTargetModObj g
  let : MulAction ℂˣ (ComplexPoint W.over) := masterTargetMulAction g
  let : ContinuousSMul ℂˣ (ComplexPoint W.over) := masterTarget_continuousSMul g
  let F := ComplexPoint Bl[X.over,I]
  let : MulAction ℂˣ F := Action.instMulAction (Action.trivial (V := Type) ℂˣ F)
  let : ContinuousSMul ℂˣ F := trivialTorusAction_continuousSMul F
  let E : BorelCohomologyRing (ComplexPoint W.over) ℂ := (masterBorelSupportGysin (R := ℂ) X.over I r hr codim g).1 1
  let H := BorelCohomologyRing (ComplexPoint W.over) ℂ
  let : Module (Polynomial ℂ) H := Module.compHom H (Polynomial.aeval (R := ℂ)
    (borelLambda (ComplexPoint W.over) ℂ)).toRingHom
  refine fun h d v hv => ?_
  let D : OrdinaryCohomologyRing F ℂ := DirectSum.of _ 2 (masterExceptionalDivisorClass X.over I g)
  have hc : ∀ x : H, Commute E x := by
    intro x
    unfold E
    rw [masterBorelSupportGysin_fst_apply X.over I r hr codim g]
    let charts := masterBorelSupportCharts X.over I r hr codim g
    let smooth := charts.choose_spec.choose_spec.choose_spec.2.2
    let : ChartedSpace (Fin (charts.choose + r) → ℂ) F :=
      @ComplexPoint.instChartedSpaceForallFinComplexOfSmoothOfRelativeDimensionHomScheme
        Bl[X.over,I] _ smooth.choose_spec.choose
    let : ChartedSpace (Fin (charts.choose + r + 1) → ℂ) (ComplexPoint W.over) :=
      @ComplexPoint.instChartedSpaceForallFinComplexOfSmoothOfRelativeDimensionHomScheme
        (masterBlowup X.over I) _ smooth.choose_spec.choose_spec.choose_spec.choose
    have hs := smooth.choose_spec.choose_spec.choose_spec.choose_spec
    exact finiteBorelComplexGysin_one_commute (D := F) (Y := ComplexPoint W.over)
      (charts.choose + r) (Point.continuousMap g.special)
      (masterFixedInclusion_equivariant g (coprod.inr ≫ coprod.inl) (iF := g.special) (by simp))
      hs.2.1 hs.2.2.2 x
  have heq := masterFixedInclusion_equivariant g (coprod.inr ≫ coprod.inl)
    (iF := g.special) (by simp)
  have hv' := (masterBorelTangentCoefficient_iff_geometricBorelTangentCoefficient X I g d v).mp hv
  rw [masterBorelRestrictionHom_apply]
  refine geometricTangent_partialFractions_of_contact_relation W E hc
    (fun B cor hgeo => uniform_contact_recurrence cor E (h B cor hgeo)) F
    (fun k => masterNormalFactorXt X.over I g (k.val : ℤ)) D
    (Point.continuousMap g.special) heq ?_ ?_ ?_ ?_ d v hv'
  · have he := masterBorelSupportGysin_fst_restriction_eq_lambda_sub_mul X.over I r hr codim g 1
    rw [masterBorelRestriction_apply, mul_one] at he
    exact he
  · exact (masterExceptionalClass_central_nilpotent X.over I g).1
  · intro k
    obtain ⟨_, hu⟩ := masterExceptionalLineUnit X.over I r hr codim g (k.val : ℤ)
    exact hu.map (Subring.center (LocalizedBorelLoopCohomology F ℂ)).subtype
  · intro k
    refine (embedOrdinaryToLocalized_spec.2.2 X.over I g (k.val : ℤ)).trans ?_
    rw [(fixedDivisorBorelLaurentEvaluation_spec F).1, neg_add_eq_sub, Int.cast_natCast]

end HodgeAtoms

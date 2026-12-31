module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_rational_bulk_shift
public import HodgeAtoms.Nodes.«def».iritani.equivariant_fundamental_solution_operator
public import HodgeAtoms.Nodes.«def».iritani.master_borel_exceptional_gysin_pullback
public import HodgeAtoms.Nodes.«def».iritani.borel_loop_map
public import HodgeAtoms.Nodes.«def».iritani.rational_bulk_lattice_inclusion
public import HodgeAtoms.Nodes.«def».iritani.master_borel_kirwan_evaluation_public.masterKirwanMapTotal
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.bulk_coordinate_completion.countable_super_polynomial_algebra_public.monomialBidegree
import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.generation.shift_system
import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.generation.core
import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.generation.scalar_loops
import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.generation.conjugated_convolution
import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.generation.kernel_lead
import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.generation.shift_families
import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.leading.degree_shift
import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.leading.loop_linear_maps.api
import HodgeAtoms.Nodes.«def».iritani.master_borel_exceptional_gysin_pullback.degree
import HodgeAtoms.Nodes.«def».iritani.equivariant_fundamental_solution_operator.kernel
import HodgeAtoms.Nodes.«def».iritani.borel_loop_integer_grading_public.borelLoopIntegerGrading.api
import HodgeAtoms.Nodes.«def».iritani.borel_loop_integer_grading_public.borelLoopIntegerDegree.api
import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.generation.shift_values
import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.generation.leading_family

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry
open scoped MonObj
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group

namespace HodgeAtoms

set_option quotPrecheck false

local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "Index" => {a : ℕ // 0 < a}

variable (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
  [IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
  (r : ℕ) (hr : 2 ≤ r)
  (hcodim : ∀ z : I.subscheme, ∃ m : ℕ,
    (m : ℕ∞) = Order.coheight z ∧
    ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
  (g : degenerationGeometry X.over I
    ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)

local notation "W[" X ", " I "]" => masterEquivariantTarget X I
local notation "F[" X ", " I "]" => ComplexPoint (W[X, I]).over
local notation "Zc[" X ", " I "]" => Over.mk ((I).subschemeι ≫ (X).hom)
local notation "Blc[" X ", " I "]" => Over.mk ((I).blowUpπ ≫ (X).hom)
local notation "D[" X ", " I "]" => effectiveNumericalCurveClasses (W[X, I]).structureMap
local notation "N₁[" X "]" => oneCycleGroup (X).left ⧸
  (⨅ L : InvertibleSheaf (X).left, (oneCyclePairing (X).hom L).ker)

variable (ω : AmpleRealDivisorClass (W[X, I]).scheme) (degree : Index → ℕ)

local notation "Energy[" X ", " I ", " ω "]" =>
  (ampleCurveEnergy (W[X, I]).structureMap ω).comp (D[X, I]).subtype
local notation "L[" X ", " I "]" => LocalizedBorelLoopCohomology F[X, I] ℂ
local notation "Grading[" X ", " I "]" =>
  (⟨localizedBorelLoopDegree F[X, I] ℂ, localizedBorelLoopDegree_isInternal F[X, I] ℂ⟩ :
    TauCeti.InternalGrading ℂ L[X, I] ℤ)
local notation "C[" X ", " I ", " ω ", " degree "]" =>
  gradedNovikovBulkCompletion ℂ L[X, I] Grading[X, I] D[X, I] (novikovCurveDegree W[X, I])
    Energy[X, I, ω] degree
local notation "BulkMonomial[" degree "]" =>
  (({a : Index // Even (degree a)} →₀ ℕ) × Finset {a : Index // Odd (degree a)})
local notation "coeff[" X ", " I ", " ω ", " degree "]" =>
  gradedNovikovBulkCoeff ℂ L[X, I] Grading[X, I] D[X, I] (novikovCurveDegree W[X, I])
    Energy[X, I, ω] degree


variable (bulk : letI := masterTargetMulAction g
    letI := masterTarget_continuousSMul g
    Index → BorelCohomologyRing F[X, I] ℂ)
  (hbulk : ∀ a q, q ≠ degree a → (bulk a) q = 0)
  (a b : D[X, I])
  (ha : masterEffectiveOrdinaryCoordinate X I r hr hcodim g a =
    (⟨(0, ![1, 0, 0]), rfl⟩ : masterOrdinaryCoordinateSubgroup N₁[X.over]) -
      (⟨(0, ![0, 1, 0]), rfl⟩ : masterOrdinaryCoordinateSubgroup N₁[X.over]))
  (hb : masterEffectiveOrdinaryCoordinate X I r hr hcodim g b =
    (⟨(0, ![0, 1, 0]), rfl⟩ : masterOrdinaryCoordinateSubgroup N₁[X.over]))

local notation "Ker[" X ", " I ", " g ", " degree ", " bulk ", " hbulk "]" =>
  (fun (q : D[X, I]) (m : BulkMonomial[degree]) =>
    (@equivariantFundamentalSolutionCoefficient W[X, I] (masterTargetModObj g)
      (masterTargetMulAction g) (masterTarget_continuousSMul g) (masterTarget_action_coordinates g)
      Index _ degree (fun a => bulk a) hbulk q (bulkIndexExponent (d := degree) m)).restrictScalars ℂ)
local notation "Sol[" X ", " I ", " g ", " ω ", " degree ", " bulk ", " hbulk "]" =>
  (@equivariantFundamentalSolutionEquiv W[X, I] (masterTargetModObj g) (masterTargetMulAction g)
    (masterTarget_continuousSMul g) (masterTarget_action_coordinates g) ω degree
    (fun a => bulk a) hbulk)

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "Loop[" X ", " I "]" => BorelLoopCohomologyRing F[X, I] ℂ
local notation "LoopZ[" X ", " I "]" =>
  BorelLoopCohomologyRing (ComplexPoint (Over.mk ((I).subschemeι ≫ (SmoothProjectiveComplexVariety.over X).hom))) ℂ
local notation "ι[" X ", " I "]" => borelLoopToRational F[X, I]
local notation "exc[" X ", " I ", " r ", " hr ", " hcodim ", " g ", " h "]" =>
  borelLoopMap (masterBorelExceptionalGysinPullback (SmoothProjectiveComplexVariety.over X)
    ⟨inferInstance, inferInstance⟩ I r hr hcodim g h)
local notation "Incl[" X ", " I ", " ω ", " degree "]" =>
  rationalBulkLatticeInclusion F[X, I] D[X, I] (novikovCurveDegree W[X, I]) Energy[X, I, ω] degree
local notation "coeffP[" X ", " I ", " ω ", " degree "]" =>
  gradedNovikovBulkCoeff ℂ (BorelLoopCohomologyRing F[X, I] ℂ) (borelLoopIntegerGrading F[X, I])
    D[X, I] (novikovCurveDegree W[X, I]) Energy[X, I, ω] degree

variable (h : DegenerationHyperplaneClasses g)

include ha hb in
/-- Every homogeneous family of polynomial loops is the sum, after the fundamental solution, of a
combination of homogeneous lifts of a basis, of the unit shift of a homogeneous family of weight two
less, and of the quotient by the class with coordinate `x - y` of the inverse shift of a homogeneous
family. -/
theorem masterHomogeneous_family_generation :
    letI := masterTargetModObj g
    letI := masterTargetMulAction g
    letI := masterTarget_continuousSMul g
    letI : MulAction ℂˣ (ComplexPoint X.over) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint X.over))
    letI := trivialTorusAction_continuousSMul (ComplexPoint X.over)
    letI : MulAction ℂˣ (ComplexPoint (Over.mk (I.subschemeι ≫ X.over.hom))) :=
      Action.instMulAction
        (Action.trivial (V := Type) ℂˣ (ComplexPoint (Over.mk (I.subschemeι ≫ X.over.hom))))
    letI := trivialTorusAction_continuousSMul
      (ComplexPoint (Over.mk (I.subschemeι ≫ X.over.hom)))
    letI : MulAction ℂˣ (ComplexPoint (Over.mk (I.blowUpπ ≫ X.over.hom))) :=
      Action.instMulAction
        (Action.trivial (V := Type) ℂˣ (ComplexPoint (Over.mk (I.blowUpπ ≫ X.over.hom))))
    letI := trivialTorusAction_continuousSMul
      (ComplexPoint (Over.mk (I.blowUpπ ≫ X.over.hom)))
    letI := g.action
    letI : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint (masterBlowup X.over I)) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over S))
    letI : MulAction ℂˣ (ComplexPoint (masterBlowup X.over I)) :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
    letI := complexPoint_continuousSMul (masterBlowup X.over I)
    ∀ (K : ℕ) (β : Module.Basis (Fin K) ℂ
        (OrdinaryCohomologyRing (ComplexPoint (Over.mk (I.blowUpπ ≫ X.over.hom))) ℂ))
      (lifts : Fin K → BorelCohomologyRing F[X, I] ℂ) (deg : Fin K → ℕ),
      (∀ i n, n ≠ deg i → (lifts i) n = 0 ∧ (β i) n = 0) →
      (∀ i, ConcreteCategory.hom (kirwanMapXTilde h (deg i))
        ((lifts i) (deg i)) = (β i) (deg i)) →
    ∀ (w : ℤ) (v : D[X, I] → BulkMonomial[degree] → Loop[X, I]),
      (∀ q m, v q m ∈ (borelLoopIntegerGrading F[X, I]).piece
        (w - novikovCurveDegree W[X, I] q -
          (CountableSuperPolynomialAlgebra.monomialBidegree degree m).1)) →
      ∃ (c : D[X, I] → BulkMonomial[degree] → Fin K → Polynomial ℂ)
        (u₀ u₁ u₂ : D[X, I] → BulkMonomial[degree] → Loop[X, I]),
        (∀ q m i k, (c q m i).coeff k ≠ 0 → (deg i : ℤ) + 2 * (k : ℤ) =
          w - novikovCurveDegree W[X, I] q -
            (CountableSuperPolynomialAlgebra.monomialBidegree degree m).1) ∧
        (∀ q m k, (u₀ q m).coeff k = ∑ i, (c q m i).coeff k • lifts i) ∧
        (∀ q m, u₁ q m ∈ (borelLoopIntegerGrading F[X, I]).piece
          (w - 2 - novikovCurveDegree W[X, I] q -
            (CountableSuperPolynomialAlgebra.monomialBidegree degree m).1)) ∧
        (∀ q m, u₂ q m ∈ (borelLoopIntegerGrading F[X, I]).piece
          (w - 2 * ((r : ℤ) - 1) - novikovCurveDegree W[X, I] q -
            (CountableSuperPolynomialAlgebra.monomialBidegree degree m).1)) ∧
        ∀ V V₀ U₁ U₂ : C[X, I, ω, degree],
          (∀ q m, coeff[X, I, ω, degree] q m V = ι[X, I] (v q m)) →
          (∀ q m, coeff[X, I, ω, degree] q m V₀ = ι[X, I] (u₀ q m)) →
          (∀ q m, coeff[X, I, ω, degree] q m U₁ = ι[X, I] (u₁ q m)) →
          (∀ q m, coeff[X, I, ω, degree] q m U₂ = ι[X, I] (u₂ q m)) →
          (∀ q m, coeff[X, I, ω, degree] q m (Sol[X, I, g, ω, degree, bulk, hbulk] V) =
            coeff[X, I, ω, degree] q m (Sol[X, I, g, ω, degree, bulk, hbulk] V₀) +
            coeff[X, I, ω, degree] q m (masterRationalBulkShift X I r hr hcodim g ω degree 1
              (Sol[X, I, g, ω, degree, bulk, hbulk] U₁)) +
            coeff[X, I, ω, degree] (q + a) m (masterRationalBulkShift X I r hr hcodim g ω degree (-1)
              (Sol[X, I, g, ω, degree, bulk, hbulk] U₂))) ∧
          ∀ q m, (¬ ∃ q', q' + a = q) →
            coeff[X, I, ω, degree] q m (masterRationalBulkShift X I r hr hcodim g ω degree (-1)
              (Sol[X, I, g, ω, degree, bulk, hbulk] U₂)) = 0 := by
  letI := masterTargetModObj g
  letI := masterTargetMulAction g
  letI := masterTarget_continuousSMul g
  letI : MulAction ℂˣ (ComplexPoint X.over) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint X.over))
  letI := trivialTorusAction_continuousSMul (ComplexPoint X.over)
  letI : MulAction ℂˣ (ComplexPoint (Over.mk (I.subschemeι ≫ X.over.hom))) :=
    Action.instMulAction
      (Action.trivial (V := Type) ℂˣ (ComplexPoint (Over.mk (I.subschemeι ≫ X.over.hom))))
  letI := trivialTorusAction_continuousSMul
    (ComplexPoint (Over.mk (I.subschemeι ≫ X.over.hom)))
  letI : MulAction ℂˣ (ComplexPoint (Over.mk (I.blowUpπ ≫ X.over.hom))) :=
    Action.instMulAction
      (Action.trivial (V := Type) ℂˣ (ComplexPoint (Over.mk (I.blowUpπ ≫ X.over.hom))))
  letI := trivialTorusAction_continuousSMul
    (ComplexPoint (Over.mk (I.blowUpπ ≫ X.over.hom)))
  letI := g.action
  letI : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint (masterBlowup X.over I)) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  letI : MulAction ℂˣ (ComplexPoint (masterBlowup X.over I)) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  letI := complexPoint_continuousSMul (masterBlowup X.over I)
  letI := effectiveCurveAntidiagonal (W[X, I]).structureMap ω
  intro K β lifts deg hdeg hkir w v hv
  obtain ⟨σ, hσ⟩ := exists_loopOfScalars lifts
  choose CP hCP using exists_weightSubgroup deg
  obtain ⟨ha0, hb0, hab0⟩ := masterFibreClasses_ne_zero X I r hr hcodim g a b ha hb
  have hK := masterFundamentalSolution_kernel_zero X I g degree bulk hbulk
  have hwt := effectiveCurveEnergy_nonneg W[X, I] ω
  have hwtpos := effectiveCurveEnergy_pos W[X, I] ω
  have hcan : ∀ a b c : D[X, I], a + c = b + c → a = b := fun _ _ _ h => add_right_cancel h
  let E : LoopZ[X, I] →+ Loop[X, I] :=
    AddMonoidHom.mk' (fun v => exc[X, I, r, hr, hcodim, g, h] v) fun v v' => by
      have h1 := map_add (borelLoopMapLM (masterBorelExceptionalGysinPullback X.over
        ⟨inferInstance, inferInstance⟩ I r hr hcodim g h)) v v'
      exact (borelLoopMapLM_apply _ (v + v')).symm.trans (h1.trans
        (congrArg₂ (fun x y : Loop[X, I] => x + y) (borelLoopMapLM_apply _ v)
          (borelLoopMapLM_apply _ v')))
  have hσmem : ∀ n, ∀ c ∈ CP n, σ c ∈ (borelLoopIntegerGrading F[X, I]).piece n := fun n c hc =>
    loopOfScalars_mem_piece lifts deg (fun i n hn => (hdeg i n hn).1) c (σ c) (hσ c) n
      ((hCP n c).mp hc)
  have hexc : ∀ n, ∀ c ∈ (borelLoopIntegerGrading (R := ℂ)
      (ComplexPoint (Over.mk (I.subschemeι ≫ X.over.hom)))).piece n,
      E c ∈ (borelLoopIntegerGrading F[X, I]).piece (n + 2) := fun n c hc => by
    rw [borelLoopIntegerGrading_piece] at hc ⊢
    exact borelLoopMap_mem_borelLoopIntegerDegree_add _ 2
      (masterBorelExceptionalGysinPullback_degree X I r hr hcodim g h) n c hc
  have hda := masterFibreClass_degree X I r hr hcodim g ω a ha
  obtain ⟨c, u₁, u₂, g₁, s, hc, hu₁, hu₂, hg₁, hs, hsum⟩ := generation_of_leading_values degree
    Energy[X, I, ω] hwt hwtpos hcan Ker[X, I, g, degree, bulk, hbulk] hK
    (novikovCurveDegree W[X, I])
    (fun m => (CountableSuperPolynomialAlgebra.monomialBidegree degree m).1)
    (borelLoopToRational F[X, I]).toAddMonoidHom σ E
    (fun n => ((borelLoopIntegerGrading F[X, I]).piece n).toAddSubgroup) CP
    (fun n => ((borelLoopIntegerGrading (R := ℂ)
      (ComplexPoint (Over.mk (I.subschemeι ≫ X.over.hom)))).piece n).toAddSubgroup) 2 hσmem hexc
    (masterBulkShiftComponentXt X I r hr hcodim g 1).toAddMonoidHom
    (masterBulkShiftComponentX X I r hr hcodim g 1).toAddMonoidHom
    (masterBulkShiftComponentZ X I r hr hcodim g 1).toAddMonoidHom (b + a) b hab0 hb0
    (masterShift_one_homogeneous_family X I r hr hcodim g ω degree bulk hbulk a b ha hb)
    (masterBulkShiftComponentX X I r hr hcodim g (-1)).toAddMonoidHom
    (masterBulkShiftComponentZ X I r hr hcodim g (-1)).toAddMonoidHom
    (masterBulkShiftComponentXt X I r hr hcodim g (-1)).toAddMonoidHom a b ha0 hb0 hab0
    (masterShift_neg_one_homogeneous_family X I r hr hcodim g ω degree bulk hbulk a b ha hb)
    (fun c e mb he => masterExceptional_infinity_shift_eq_zero X I r hr hcodim g ω degree bulk hbulk
      a ha h e mb he c)
    (fun n v hv => by
      obtain ⟨c, c₀, c₁, c₂, gam, h1, h2, h3, h4, h5, h6⟩ := masterHomogeneous_leading_values X I r hr
        hcodim g ω degree bulk hbulk a b ha hb h K β lifts deg hdeg hkir n v hv
      have h7 : c₀ = σ c := Polynomial.ext fun k => (h2 k).trans (hσ c k).symm
      rw [h7] at h6
      exact ⟨c, (hCP n c).mpr h1, c₁, h3, c₂, h4, gam, h5, h6⟩)
    w v hv
  refine ⟨c, fun q m => σ (c q m), u₁, u₂, fun q m => (hCP _ _).mp (hc q m),
    fun q m => hσ (c q m), hu₁, fun q m => ?_, fun V V₀ U₁ U₂ hV hV₀ hU₁ hU₂ => ?_⟩
  · have h1 := hu₂ q m
    have h2 : w - 2 + novikovCurveDegree W[X, I] a - novikovCurveDegree W[X, I] q -
        (CountableSuperPolynomialAlgebra.monomialBidegree degree m).1 =
        w - 2 * ((r : ℤ) - 1) + 0 - novikovCurveDegree W[X, I] q -
          (CountableSuperPolynomialAlgebra.monomialBidegree degree m).1 := by
      rw [hda]
      ring
    rw [h2, add_zero] at h1
    exact h1
  have eV : (fun q m => coeff[X, I, ω, degree] q m V) = fun q m => ι[X, I] (v q m) := funext₂ hV
  have eV₀ : (fun q m => coeff[X, I, ω, degree] q m V₀) = fun q m => ι[X, I] (σ (c q m)) :=
    funext₂ hV₀
  have eU₁ : (fun q m => coeff[X, I, ω, degree] q m U₁) = fun q m => ι[X, I] (u₁ q m) :=
    funext₂ hU₁
  have eU₂ : (fun q m => coeff[X, I, ω, degree] q m U₂) = fun q m => ι[X, I] (u₂ q m) :=
    funext₂ hU₂
  have h₂ (q : D[X, I]) (m : BulkMonomial[degree]) :
      coeff[X, I, ω, degree] q m (masterRationalBulkShift X I r hr hcodim g ω degree (-1)
        (Sol[X, I, g, ω, degree, bulk, hbulk] U₂)) =
      curveTranslate a (bulkKernelConvolution degree Ker[X, I, g, degree, bulk, hbulk] s) q m := by
    have h1 := masterRationalBulkShift_neg_one_convolution X I r hr hcodim g ω degree bulk hbulk a b
      ha hb U₂ q m
    rw [eU₂] at h1
    refine h1.trans ((hs q m).symm.trans ?_)
    rw [bulkKernelConvolution_translate degree hcan]
  have h₁ (q : D[X, I]) (m : BulkMonomial[degree]) :
      coeff[X, I, ω, degree] q m (masterRationalBulkShift X I r hr hcodim g ω degree 1
        (Sol[X, I, g, ω, degree, bulk, hbulk] U₁)) =
      bulkKernelConvolution degree Ker[X, I, g, degree, bulk, hbulk] g₁ q m := by
    have h1 := masterRationalBulkShift_one_convolution X I r hr hcodim g ω degree bulk hbulk a b
      ha hb U₁ q m
    rw [eU₁] at h1
    exact h1.trans (hg₁ q m).symm
  refine ⟨fun q m => ?_, fun q m hq => (h₂ q m).trans (curveTranslate_eq_zero a _ q m hq)⟩
  have e : (fun q m => ι[X, I] (v q m)) = (fun q m => ι[X, I] (σ (c q m))) + g₁ + s :=
    funext₂ hsum
  rw [h₁, h₂, curveTranslate_add hcan,
    masterFundamentalSolution_coeff_eq_convolution X I g ω degree bulk hbulk V q m,
    masterFundamentalSolution_coeff_eq_convolution X I g ω degree bulk hbulk V₀ q m, eV, eV₀, e,
    bulkKernelConvolution_add, bulkKernelConvolution_add]
  rfl

end HodgeAtoms

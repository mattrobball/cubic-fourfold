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

import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.generation.leading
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
import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.leading.lifts
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.bulk_coordinate_completion.countable_super_polynomial_algebra.api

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

include ω degree bulk hbulk ha hb in
/-- Every homogeneous polynomial loop is a combination of the homogeneous lifts of a basis plus the
homogeneous leading values of the two shifts and of the quotient of the inverse shift by the class
with coordinate `x - y`. -/
theorem masterHomogeneous_leading_values :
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
    ∀ (n : ℤ) (v : Loop[X, I]), v ∈ (borelLoopIntegerGrading F[X, I]).piece n →
      ∃ (c : Fin K → Polynomial ℂ) (c₀ c₁ c₂ : Loop[X, I]) (gam : LoopZ[X, I]),
        (∀ i k, (c i).coeff k ≠ 0 → (deg i : ℤ) + 2 * (k : ℤ) = n) ∧
        (∀ k, c₀.coeff k = ∑ i, (c i).coeff k • lifts i) ∧
        c₁ ∈ (borelLoopIntegerGrading F[X, I]).piece (n - 2) ∧
        c₂ ∈ (borelLoopIntegerGrading F[X, I]).piece (n - 2) ∧
        gam ∈ (borelLoopIntegerGrading (R := ℂ)
          (ComplexPoint (Over.mk (I.subschemeι ≫ X.over.hom)))).piece
            (n - 2 + novikovCurveDegree W[X, I] a - 2) ∧
        ι[X, I] v = ι[X, I] c₀ + masterBulkShiftComponentXt X I r hr hcodim g 1 (ι[X, I] c₁) +
          masterBulkShiftComponentX X I r hr hcodim g (-1) (ι[X, I] c₂) +
          (masterBulkShiftComponentX X I r hr hcodim g (-1)
              (Ker[X, I, g, degree, bulk, hbulk] a (0, ∅)
                (ι[X, I] (exc[X, I, r, hr, hcodim, g, h] gam))) +
            masterBulkShiftComponentZ X I r hr hcodim g (-1)
              (ι[X, I] (exc[X, I, r, hr, hcodim, g, h] gam))) := by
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
  intro K β lifts deg hdeg hkir n v hv
  obtain ⟨σ, hσ⟩ := exists_loopOfScalars lifts
  choose CP hCP using exists_weightSubgroup deg
  obtain ⟨ha0, hb0, hab0⟩ := masterFibreClasses_ne_zero X I r hr hcodim g a b ha hb
  have hK := masterFundamentalSolution_kernel_zero X I g degree bulk hbulk
  have hwt := effectiveCurveEnergy_nonneg W[X, I] ω
  have hwtpos := effectiveCurveEnergy_pos W[X, I] ω
  have hcan : ∀ a b c : D[X, I], a + c = b + c → a = b := fun _ _ _ h => add_right_cancel h
  let κ : Loop[X, I] →+ (ℕ → OrdinaryCohomologyRing
      (ComplexPoint (Over.mk (I.blowUpπ ≫ X.over.hom))) ℂ) :=
    AddMonoidHom.mk' (fun v k => masterKirwanMapTotal X.over I g h (v.coeff k)) fun v v' =>
      funext fun k => (congrArg _ (Polynomial.coeff_add v v' k)).trans (map_add _ _ _)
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
  have hκ : ∀ n, ∀ v ∈ (borelLoopIntegerGrading F[X, I]).piece n, ∃ c ∈ CP n, κ (σ c) = κ v := by
    intro n v hv
    rw [borelLoopIntegerGrading_piece, mem_borelLoopIntegerDegree_iff] at hv
    obtain ⟨s, f', h1, h2, h3⟩ := masterFourierHomogeneousInput_lifts X I r hr hcodim g h K β lifts
      deg hdeg hkir v n fun m k hne => by
        by_contra hk
        exact hne (hv m k hk)
    obtain ⟨c, hc⟩ := exists_scalar_polynomials deg n s h3
    let f₁ : Loop[X, I] := f'
    refine ⟨c, (hCP n c).mpr fun i k hk => h3 i k (by rwa [hc] at hk), funext fun k => ?_⟩
    have h4 : v.coeff k = (σ c).coeff k + f₁.coeff k :=
      (h1 k).trans (congrArg (· + f₁.coeff k) ((Finset.sum_congr rfl fun i _ =>
        congrArg (fun z : ℂ => z • lifts i) (hc i k).symm).trans (hσ c k).symm))
    exact ((congrArg _ h4).trans ((map_add _ _ _).trans
      ((congrArg _ (h2 k)).trans (add_zero _)))).symm
  obtain ⟨c, hc, c₁, hc₁, c₂, hc₂, gam, hgam, hdec⟩ := homogeneous_leading_values degree
    Energy[X, I, ω] hwt hwtpos hcan Ker[X, I, g, degree, bulk, hbulk] hK
    (novikovCurveDegree W[X, I])
    (fun m => (CountableSuperPolynomialAlgebra.monomialBidegree degree m).1)
    (by
      rw [CountableSuperPolynomialAlgebra.monomialBidegree_def]
      simp)
    Grading[X, I] (borelLoopIntegerGrading F[X, I])
    (borelLoopIntegerGrading (R := ℂ) (ComplexPoint (Over.mk (I.subschemeι ≫ X.over.hom))))
    (borelLoopToRational F[X, I]).toAddMonoidHom
    (fun n x hx => borelLoopLocalization_preservesDegree F[X, I] n hx) σ E CP 2 hσmem
    hexc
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
    κ hκ
    (fun v hv0 => masterKirwanKernel_leading_values X I r hr hcodim g ω degree bulk hbulk a b ha hb h
      v fun k => congrFun hv0 k) n v hv
  exact ⟨c, σ c, c₁, c₂, gam, (hCP n c).mp hc, hσ c, hc₁, hc₂, hgam, hdec⟩

end HodgeAtoms

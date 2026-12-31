module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_rational_bulk_shift
public import HodgeAtoms.Nodes.«def».iritani.equivariant_fundamental_solution_operator
public import HodgeAtoms.Nodes.«def».iritani.master_borel_exceptional_gysin_pullback
public import HodgeAtoms.Nodes.«def».iritani.borel_loop_map
public import HodgeAtoms.Nodes.«def».iritani.rational_bulk_lattice_inclusion
public import HodgeAtoms.Nodes.«def».iritani.master_borel_kirwan_evaluation_public.masterKirwanMapTotal
public import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.generation.convolution_order
public import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.generation.shift_system
import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.generation.shift_values
import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.generation.conjugated_convolution
import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.leading.infinity_component
import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.leading.k0_identity
import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.leading.loop_linear_maps.api
import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.leading.kernel_generation
import HodgeAtoms.Nodes.«def».iritani.master_effective_ordinary_coordinate.api
import HodgeAtoms.Nodes.«def».iritani.equivariant_fundamental_solution_operator.kernel
import HodgeAtoms.Nodes.«def».iritani.seidel_space.correspondence.api
import HodgeAtoms.Nodes.«def».iritani.rational_bulk_lattice_inclusion.api
import HodgeAtoms.Nodes.«def».iritani.graded_novikov_bulk.map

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

/-- Every family vanishes strictly below the zero index. -/
theorem vanishesBelow_zero {H M : Type} [AddCommGroup H] [Module ℂ H] [AddCommMonoid M]
    [Finset.HasAntidiagonal M] (d : Index → ℕ) (wt : M →+ ℝ) (hwt : ∀ q, 0 ≤ wt q) (hwtpos : ∀ q : M, q ≠ 0 → 0 < wt q)
    (f : M → BulkMonomial[d] → H) : VanishesBelow d f 0 (0, ∅) :=
  vanishesBelow_intro d fun q m hq hm hne => absurd (Prod.ext
    (by
      obtain ⟨e, he⟩ := hq
      by_contra hq0
      have h1 := congrArg wt he
      rw [map_add, map_zero] at h1
      exact absurd h1 (ne_of_gt (add_pos_of_nonneg_of_pos (hwt e) (hwtpos q hq0))))
    (le_antisymm hm (Prod.le_def.mpr ⟨zero_le, Finset.empty_subset _⟩))) hne

/-- The ordinary coordinate of the zero class is zero. -/
theorem masterEffectiveOrdinaryCoordinate_zero :
    masterEffectiveOrdinaryCoordinate X I r hr hcodim g 0 = 0 :=
  add_left_cancel (a := masterEffectiveOrdinaryCoordinate X I r hr hcodim g 0) (by
    rw [← masterEffectiveOrdinaryCoordinate_add, add_zero, add_zero])

include ha hb in
/-- The effective classes with coordinates `x - y`, `y` and `x` are not zero. -/
theorem masterFibreClasses_ne_zero : a ≠ 0 ∧ b ≠ 0 ∧ b + a ≠ 0 := by
  have h0 := masterEffectiveOrdinaryCoordinate_zero X I r hr hcodim g
  refine ⟨?_, ?_, ?_⟩
  · rintro rfl
    have h1 : ((0 : Fin 3 → ℤ) 0) = 1 - 0 :=
      congrArg (fun t : masterOrdinaryCoordinateSubgroup N₁[X.over] => t.val.2 0) (h0.symm.trans ha)
    exact absurd h1 (by decide)
  · rintro rfl
    have h1 : ((0 : Fin 3 → ℤ) 1) = 1 :=
      congrArg (fun t : masterOrdinaryCoordinateSubgroup N₁[X.over] => t.val.2 1) (h0.symm.trans hb)
    exact absurd h1 (by decide)
  · intro hba
    have h2 := masterEffectiveOrdinaryCoordinate_add X I r hr hcodim g b a
    rw [hba, h0, ha, hb, add_sub_cancel] at h2
    have h1 : ((0 : Fin 3 → ℤ) 0) = 1 :=
      congrArg (fun t : masterOrdinaryCoordinateSubgroup N₁[X.over] => t.val.2 0) h2
    exact absurd h1 (by decide)

/-- The coefficient of the fundamental solution at the zero index is the identity. -/
theorem masterFundamentalSolution_kernel_zero :
    letI := masterTargetModObj g
    letI := masterTargetMulAction g
    letI := masterTarget_continuousSMul g
    Ker[X, I, g, degree, bulk, hbulk] 0 (0, ∅) = LinearMap.id := by
  letI := masterTargetModObj g
  letI := masterTargetMulAction g
  letI := masterTarget_continuousSMul g
  refine LinearMap.ext fun v => ?_
  show equivariantFundamentalSolutionCoefficient W[X, I] (masterTarget_action_coordinates g) degree
    (fun a => bulk a) hbulk 0 (bulkIndexExponent (d := degree) (0, ∅)) v = v
  rw [bulkIndexExponent_zero]
  exact equivariantFundamentalSolutionCoefficient_zero_apply W[X, I]
    (masterTarget_action_coordinates g) degree (fun a => bulk a) hbulk v

include ω ha in
/-- The infinity component of the inverse shift vanishes on the coefficients of the fundamental
solution at a class pushed forward from the exceptional divisor, unless the curve exponent is a
translate by the class with coordinate `x - y`. -/
theorem masterExceptional_infinity_shift_eq_zero (e : D[X, I]) (mb : BulkMonomial[degree])
    (he : ¬ ∃ e', e' + a = e) :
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
    ∀ gam : LoopZ[X, I], masterBulkShiftComponentX X I r hr hcodim g (-1)
      (Ker[X, I, g, degree, bulk, hbulk] e mb (ι[X, I] (exc[X, I, r, hr, hcodim, g, h] gam))) = 0 := by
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
  intro gam
  refine (masterBulkShiftComponentX_apply X I r hr hcodim g ω degree (-1) _).trans ?_
  have h1 : (masterBorelRestrictionHom X.over I g (Ker[X, I, g, degree, bulk, hbulk] e mb
      (ι[X, I] (exc[X, I, r, hr, hcodim, g, h] gam)))).1 = 0 :=
    masterFundamentalSolution_exceptional_infinity_component X I r hr hcodim g h
      (masterBlowup_left X.over I ▸ ω) degree bulk hbulk e (bulkIndexExponent (d := degree) mb)
      (fun d' hd => he ⟨d', masterEffectiveOrdinaryCoordinate_injective X I r hr hcodim g (by
        rw [masterEffectiveOrdinaryCoordinate_add, ha]
        exact hd.symm)⟩) gam
  rw [h1, map_zero, mul_zero]
  exact map_zero (masterBorelRestrictionEquiv X.over I r hr hcodim g).symm

include ω ha hb in
/-- A polynomial loop in the kernel of the Kirwan map is the sum of the leading values of the two
shifts and of the leading value of the inverse shift, divided by the class with coordinate `x - y`,
at a class pushed forward from the exceptional divisor. -/
theorem masterKirwanKernel_leading_values :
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
    ∀ f : Loop[X, I], (∀ n : ℕ, masterKirwanMapTotal X.over I g h (f.coeff n) = 0) →
      ∃ (c₁ c₂ : Loop[X, I]) (gam : LoopZ[X, I]),
        ι[X, I] f = masterBulkShiftComponentXt X I r hr hcodim g 1 (ι[X, I] c₁) +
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
  intro f hf
  obtain ⟨c₁, c₂, c₃, -, -, hc₃, s₃, gam, α, hg, -, hs, -, hdec⟩ :=
    masterFourierHomogeneousInput_kirwan_kernel_generation X I r hr hcodim g h ω degree bulk hbulk
      f hf
  have hincl (x) (q : D[X, I]) (m : BulkMonomial[degree]) :
      coeff[X, I, ω, degree] q m (Incl[X, I, ω, degree] x) =
        ι[X, I] (coeffP[X, I, ω, degree] q m x) := by
    rw [rationalBulkLatticeInclusion_eq_map]
    exact gradedNovikovBulkMap_coeff (borelLoopIntegerGrading F[X, I]) Grading[X, I] D[X, I]
      (novikovCurveDegree W[X, I]) Energy[X, I, ω] degree (borelLoopToRational F[X, I])
      (borelLoopLocalization_preservesDegree F[X, I]) x q m
  obtain ⟨ha0, hb0, hab0⟩ := masterFibreClasses_ne_zero X I r hr hcodim g a b ha hb
  have hK := masterFundamentalSolution_kernel_zero X I g degree bulk hbulk
  have hwt := effectiveCurveEnergy_nonneg W[X, I] ω
  have hwtpos := effectiveCurveEnergy_pos W[X, I] ω
  have hcan : ∀ a b c : D[X, I], a + c = b + c → a = b := fun _ _ _ h => add_right_cancel h
  have h₁ := (conjugatedShift_lead degree Energy[X, I, ω] hwt hwtpos hcan
    Ker[X, I, g, degree, bulk, hbulk] hK
    (masterBulkShiftComponentXt X I r hr hcodim g 1).toAddMonoidHom
    (masterBulkShiftComponentX X I r hr hcodim g 1).toAddMonoidHom
    (masterBulkShiftComponentZ X I r hr hcodim g 1).toAddMonoidHom (b + a) b hab0 hb0 _ _
    (fun q m => (masterConjugatedRationalBulkShift_convolution X I r hr hcodim g ω degree bulk hbulk
      1 (Incl[X, I, ω, degree] c₁) q m).trans (masterRationalBulkShift_one_convolution X I r hr
        hcodim g ω degree bulk hbulk a b ha hb (Incl[X, I, ω, degree] c₁) q m)) 0 (0, ∅)
    (vanishesBelow_zero degree Energy[X, I, ω] hwt hwtpos _)).2
  have h₂ := (conjugatedShift_lead degree Energy[X, I, ω] hwt hwtpos hcan
    Ker[X, I, g, degree, bulk, hbulk] hK
    (masterBulkShiftComponentX X I r hr hcodim g (-1)).toAddMonoidHom
    (masterBulkShiftComponentZ X I r hr hcodim g (-1)).toAddMonoidHom
    (masterBulkShiftComponentXt X I r hr hcodim g (-1)).toAddMonoidHom a (b + a) ha0 hab0 _ _
    (fun q m => (masterConjugatedRationalBulkShift_convolution X I r hr hcodim g ω degree bulk hbulk
      (-1) (Incl[X, I, ω, degree] c₂) q m).trans (masterRationalBulkShift_neg_one_convolution X I r
        hr hcodim g ω degree bulk hbulk a b ha hb (Incl[X, I, ω, degree] c₂) q m)) 0 (0, ∅)
    (vanishesBelow_zero degree Energy[X, I, ω] hwt hwtpos _)).2
  have hval (q : D[X, I]) (m : BulkMonomial[degree]) :
      coeff[X, I, ω, degree] q m (Incl[X, I, ω, degree] c₃) ∈
        Set.range fun c : LoopZ[X, I] => ι[X, I] (exc[X, I, r, hr, hcodim, g, h] c) := by
    by_cases hq : q ≠ 0 ∨ m ≠ (0, ∅)
    · refine ⟨0, ?_⟩
      refine Eq.trans ?_ (hincl c₃ q m).symm
      have h1 : coeffP[X, I, ω, degree] q m c₃ = 0 := hc₃ q m hq
      rw [h1]
      exact congrArg _ ((borelLoopMapLM_apply _ _).symm.trans (map_zero (borelLoopMapLM
        (masterBorelExceptionalGysinPullback X.over ⟨inferInstance, inferInstance⟩ I r hr hcodim
          g h))))
    · push_neg at hq
      obtain ⟨rfl, rfl⟩ := hq
      exact ⟨gam, ((hincl c₃ 0 (0, ∅)).trans (congrArg _ hg)).symm⟩
  obtain ⟨s, hs1, hs2⟩ := conjugatedShift_divisible degree Energy[X, I, ω] hwt hwtpos hcan
    Ker[X, I, g, degree, bulk, hbulk] hK
    (masterBulkShiftComponentX X I r hr hcodim g (-1)).toAddMonoidHom
    (masterBulkShiftComponentZ X I r hr hcodim g (-1)).toAddMonoidHom
    (masterBulkShiftComponentXt X I r hr hcodim g (-1)).toAddMonoidHom a b hb0
    (Set.range fun c : LoopZ[X, I] => ι[X, I] (exc[X, I, r, hr, hcodim, g, h] c))
    (by
      rintro _ ⟨c, rfl⟩ e mb he
      exact masterExceptional_infinity_shift_eq_zero X I r hr hcodim g ω degree bulk hbulk a ha h
        e mb he c)
    _ _ hval
    (fun q m => (masterConjugatedRationalBulkShift_convolution X I r hr hcodim g ω degree bulk hbulk
      (-1) (Incl[X, I, ω, degree] c₃) q m).trans (masterRationalBulkShift_neg_one_convolution X I r
        hr hcodim g ω degree bulk hbulk a b ha hb (Incl[X, I, ω, degree] c₃) q m))
  have h₃ := (hs2 0 (0, ∅) (vanishesBelow_zero degree Energy[X, I, ω] hwt hwtpos _)).2
  have h₄ : coeff[X, I, ω, degree] a (0, ∅)
      (masterConjugatedRationalBulkShift X I r hr hcodim g ω degree bulk hbulk (-1)
        (Incl[X, I, ω, degree] c₃)) = s 0 (0, ∅) := by
    refine (congrFun (congrFun hs1 a) (0, ∅)).trans ?_
    have h5 := curveTranslate_add hcan a s 0 (0, ∅)
    rwa [zero_add] at h5
  have h₅ := hs 0 (0, ∅) a (by
    rw [masterEffectiveOrdinaryCoordinate_zero, zero_add]
    exact ha)
  refine ⟨coeffP[X, I, ω, degree] 0 (0, ∅) c₁, coeffP[X, I, ω, degree] 0 (0, ∅) c₂, gam, ?_⟩
  have h₆ : ι[X, I] (coeffP[X, I, ω, degree] 0 (0, ∅) s₃) =
      masterBulkShiftComponentX X I r hr hcodim g (-1)
          (Ker[X, I, g, degree, bulk, hbulk] a (0, ∅)
            (ι[X, I] (exc[X, I, r, hr, hcodim, g, h] gam))) +
        masterBulkShiftComponentZ X I r hr hcodim g (-1)
          (ι[X, I] (exc[X, I, r, hr, hcodim, g, h] gam)) := by
    have h7 : coeff[X, I, ω, degree] 0 (0, ∅) (Incl[X, I, ω, degree] c₃) =
        ι[X, I] (exc[X, I, r, hr, hcodim, g, h] gam) :=
      (hincl c₃ 0 (0, ∅)).trans (congrArg _ hg)
    rw [h7] at h₃
    exact h₅.symm.trans (h₄.trans h₃)
  refine hdec.trans ((map_add _ _ _).trans (congrArg₂ (· + ·) ((map_add _ _ _).trans
    (congrArg₂ (· + ·) ?_ ?_)) ?_))
  · exact h₁.trans (congrArg _ (hincl c₁ 0 (0, ∅)))
  · exact h₂.trans (congrArg _ (hincl c₂ 0 (0, ∅)))
  · exact (hincl s₃ 0 (0, ∅)).trans h₆

end HodgeAtoms

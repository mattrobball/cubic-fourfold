module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_rational_bulk_slice
public import HodgeAtoms.Nodes.«def».iritani.givental_shift_public.iritaniGiventalShift
public import HodgeAtoms.Nodes.«def».iritani.localized_rational_givental_space.api
public import HodgeAtoms.Nodes.«def».iritani.master_equivariant_target_public.masterTarget_continuousSMul
public import HodgeAtoms.Nodes.«def».iritani.master_equivariant_target_public.masterTarget_action_coordinates
public import HodgeAtoms.Nodes.«def».iritani.master_blowup.curve_equiv
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.child4_public.gradedNovikovBulkCompletion.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.finite_fixed_restrictions
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.finite_fixed_restrictions.api
import HodgeAtoms.Nodes.«def».iritani.givental_shift_public.graded_translation
import HodgeAtoms.Nodes.«def».iritani.givental_shift_public.graded_recovery
import HodgeAtoms.Nodes.«def».iritani.graded_novikov_bulk.shift_extension
import HodgeAtoms.Nodes.«def».iritani.master_effective_equiv
import HodgeAtoms.Nodes.«def».iritani.master_borel_localization_bijective.api
import HodgeAtoms.Nodes.«def».iritani.localized_borel_loop_degree
import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_carriers_public.BorelLoopCohomologyRing
import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_carriers_public.borelLoopGrading
import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_carriers
import Mathlib.Algebra.Group.Units.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Data.Int.Interval
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.source_map_injective.tangent_determinant
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.coordinates_and_curve_monomials.grading_of_curve_monomials
import HodgeAtoms.Nodes.«def».iritani.master_effective_ordinary_coordinate.api
import HodgeAtoms.Nodes.«def».iritani.master_effective_ordinary_coordinate.degree
import HodgeAtoms.Nodes.«def».iritani.localized_rational_givental_space_public.masterOrdinaryCoordinateSubgroup.api

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring
open scoped MonObj Classical TensorProduct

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

/-- The coefficient formula for the bulk extension of the actual pure cocharacter
shift of order `k`, normalized by removing the common factor `x^(min 0 k)`. -/
@[blueprint "master_rational_bulk_shift_spec"]
def MasterRationalBulkShiftSpec (k : ℤ) :
    letI := masterTargetMulAction g
    letI := masterTarget_continuousSMul g
    (C[X, I, ω, degree] →ₗ[ℂ] C[X, I, ω, degree]) → Prop :=
  letI := masterTargetMulAction g
  letI := masterTarget_continuousSMul g
  let β := (masterCurveCoordinates X.over I r hr hcodim g).symm (MasterCurveCoordinate.mk 0 0 0 k)
  fun M => ∀ (f : C[X, I, ω, degree]) (q : D[X, I]) (m : BulkMonomial[degree]),
    let input := masterRationalBulkSlice X I r hr hcodim g ω degree f m
    let ωBl : AmpleRealDivisorClass (masterBlowupCentre X.over I).blowUp :=
      masterBlowup_left X.over I ▸ ω
    let output := (iritaniGiventalShift X.over I r hr hcodim g ωBl β input).val
    let offset := (⟨(0, ![min 0 k, 0, 0]), rfl⟩ : masterOrdinaryCoordinateSubgroup _)
    coeff[X, I, ω, degree] q m (M f) = output.coeff ((masterEffectiveOrdinaryCoordinate X I r hr hcodim g) q + offset)

/-- Unfolding equation for `MasterRationalBulkShiftSpec`. -/
theorem MasterRationalBulkShiftSpec_def (k : ℤ)
    (M : letI := masterTargetMulAction g
      letI := masterTarget_continuousSMul g
      C[X, I, ω, degree] →ₗ[ℂ] C[X, I, ω, degree]) :
    MasterRationalBulkShiftSpec X I r hr hcodim g ω degree k M ↔
      (letI := masterTargetMulAction g
       letI := masterTarget_continuousSMul g
       ∀ (f : C[X, I, ω, degree]) (q : D[X, I]) (m : BulkMonomial[degree]),
         let input := masterRationalBulkSlice X I r hr hcodim g ω degree f m
         let ωBl : AmpleRealDivisorClass (masterBlowupCentre X.over I).blowUp :=
           masterBlowup_left X.over I ▸ ω
         let output := (iritaniGiventalShift X.over I r hr hcodim g ωBl
           ((masterCurveCoordinates X.over I r hr hcodim g).symm
             (MasterCurveCoordinate.mk 0 0 0 k)) input).val
         let offset := (⟨(0, ![min 0 k, 0, 0]), rfl⟩ : masterOrdinaryCoordinateSubgroup _)
         coeff[X, I, ω, degree] q m (M f) =
           output.coeff ((masterEffectiveOrdinaryCoordinate X I r hr hcodim g) q + offset)) := Iff.rfl

include X I r hr hcodim g ω degree

/-- Ambient coefficients of a bulk slice: at an ordinary coordinate in the range of
`masterEffectiveOrdinaryCoordinate` they are the corresponding completion coefficients,
and they vanish outside that range. -/
theorem ambientMasterRationalBulkSlice_coeff :
    letI := masterTargetMulAction g
    letI := masterTarget_continuousSMul g
    ∀ (f : C[X, I, ω, degree]) (m : BulkMonomial[degree])
      (s : masterOrdinaryCoordinateSubgroup N₁[X.over]),
    (intoAmbientLocalizedGiventalSpace X.over I r hr hcodim g (masterBlowup_left X.over I ▸ ω)
      (masterRationalBulkSlice X I r hr hcodim g ω degree f m)).coeff s =
    if h : ∃ q : D[X, I], masterEffectiveOrdinaryCoordinate X I r hr hcodim g q = s then
      coeff[X, I, ω, degree] h.choose m f
    else 0 := by
  letI := masterTargetMulAction g
  letI := masterTarget_continuousSMul g
  intro f m s
  by_cases hs : ∃ q : D[X, I], masterEffectiveOrdinaryCoordinate X I r hr hcodim g q = s
  · have hs2 := hs
    obtain ⟨q, hq⟩ := hs
    rw [dif_pos hs2]
    have hchoose := hs2.choose_spec
    have hqeq : hs2.choose = q :=
      masterEffectiveOrdinaryCoordinate_injective X I r hr hcodim g (hchoose.trans hq.symm)
    rw [hqeq, ← hq]
    exact masterRationalBulkSlice_coeff X I r hr hcodim g ω degree f m q
  · rw [dif_neg hs]
    have hmem : s.val ∉ (equivariantCurveLattice ℂ X.over I r hr hcodim _ g).2.1.1 :=
      fun hmem => hs ((masterEffectiveOrdinaryCoordinate_mem_range_iff X I r hr hcodim g s).mp hmem)
    rw [intoAmbientLocalizedGiventalSpace_coeff]
    exact dif_neg hmem

/-- Bulk slices are additive in the completed series. -/
theorem masterRationalBulkSlice_add :
    letI := masterTargetMulAction g
    letI := masterTarget_continuousSMul g
    ∀ (f₁ f₂ : C[X, I, ω, degree]) (m : BulkMonomial[degree]),
    masterRationalBulkSlice X I r hr hcodim g ω degree (f₁ + f₂) m =
      masterRationalBulkSlice X I r hr hcodim g ω degree f₁ m +
        masterRationalBulkSlice X I r hr hcodim g ω degree f₂ m := by
  letI := masterTargetMulAction g
  letI := masterTarget_continuousSMul g
  intro f₁ f₂ m
  refine (masterRationalBulkSlice_existsUnique X I r hr hcodim g ω degree (f₁ + f₂) m).unique ?_ ?_
  · intro q
    exact masterRationalBulkSlice_coeff X I r hr hcodim g ω degree (f₁ + f₂) m q
  · intro q
    have h1 : (intoAmbientLocalizedGiventalSpace X.over I r hr hcodim g
        (masterBlowup_left X.over I ▸ ω)
        (masterRationalBulkSlice X I r hr hcodim g ω degree f₁ m +
          masterRationalBulkSlice X I r hr hcodim g ω degree f₂ m)).coeff
        (masterEffectiveOrdinaryCoordinate X I r hr hcodim g q) =
      coeff[X, I, ω, degree] q m f₁ + coeff[X, I, ω, degree] q m f₂ := by
      simp only [map_add, TauCeti.NovikovSeries.coeff_add, masterRationalBulkSlice_coeff]
      rfl
    rw [h1, map_add]

/-- Bulk slices are homogeneous in the completed series. -/
theorem masterRationalBulkSlice_smul :
    letI := masterTargetMulAction g
    letI := masterTarget_continuousSMul g
    ∀ (a : ℂ) (f : C[X, I, ω, degree]) (m : BulkMonomial[degree]),
    masterRationalBulkSlice X I r hr hcodim g ω degree (a • f) m =
      a • masterRationalBulkSlice X I r hr hcodim g ω degree f m := by
  letI := masterTargetMulAction g
  letI := masterTarget_continuousSMul g
  intro a f m
  refine (masterRationalBulkSlice_existsUnique X I r hr hcodim g ω degree (a • f) m).unique ?_ ?_
  · intro q
    exact masterRationalBulkSlice_coeff X I r hr hcodim g ω degree (a • f) m q
  · intro q
    have hmem : (masterEffectiveOrdinaryCoordinate X I r hr hcodim g q).val ∈
        (equivariantCurveLattice ℂ X.over I r hr hcodim _ g).2.1.1 :=
      (masterEffectiveOrdinaryCoordinate_mem_range_iff X I r hr hcodim g _).mpr ⟨q, rfl⟩
    have h1 := intoAmbientLocalizedGiventalSpace_coeff X.over I r hr hcodim g
      (masterBlowup_left X.over I ▸ ω)
      (a • masterRationalBulkSlice X I r hr hcodim g ω degree f m)
      (masterEffectiveOrdinaryCoordinate X I r hr hcodim g q)
    dsimp only [] at h1
    rw [dif_pos hmem] at h1
    have h2 := intoAmbientLocalizedGiventalSpace_coeff X.over I r hr hcodim g
      (masterBlowup_left X.over I ▸ ω)
      (masterRationalBulkSlice X I r hr hcodim g ω degree f m)
      (masterEffectiveOrdinaryCoordinate X I r hr hcodim g q)
    dsimp only [] at h2
    rw [dif_pos hmem, masterRationalBulkSlice_coeff] at h2
    rw [h1, localizedRationalGiventalToSeries_smul, TauCeti.NovikovSeries.coeff_smul, ← h2,
      map_smul]
    rfl


/-- A finite Chern multiplier formed from central units whose values are homogeneous
of loop degree `d0` is homogeneous of loop degree `-(k * d0)`. -/
theorem iritaniChernMultiplier_mem_degree {Y : Type} [TopologicalSpace Y] [MulAction ℂˣ Y]
    [ContinuousSMul ℂˣ Y]
    (factor : ℤ → (Subring.center (LocalizedBorelLoopCohomology Y ℂ))ˣ) (d0 k : ℤ)
    (hfac : ∀ c, (factor c).1.1 ∈ localizedBorelLoopDegree Y ℂ d0) :
    (iritaniChernMultiplier (R := Subring.center (LocalizedBorelLoopCohomology Y ℂ)) factor k).1.1 ∈
      localizedBorelLoopDegree Y ℂ (-(k * d0)) := by
  classical
  letI : GradedRing (localizedBorelLoopDegree Y ℂ) :=
    { localizedBorelLoopDegreeGradedMonoid Y ℂ,
      DirectSum.IsInternal.chooseDecomposition _ (localizedBorelLoopDegree_isInternal Y ℂ) with }
  have hfacInv : ∀ c, ((factor c)⁻¹).1.1 ∈ localizedBorelLoopDegree Y ℂ (-d0) := by
    intro c
    set w : (LocalizedBorelLoopCohomology Y ℂ)ˣ :=
      (factor c).map (Subring.center (LocalizedBorelLoopCohomology Y ℂ)).subtype.toMonoidHom with hw
    have hwmem : w.1 ∈ localizedBorelLoopDegree Y ℂ d0 := hfac c
    have hinv := Units.val_inv_mem_graded w hwmem
    exact hinv
  by_cases hk0 : k < 0
  · have hcard : ((Finset.Ioc k 0).card : ℤ) * d0 = -(k * d0) := by
      rw [Int.card_Ioc]
      simp only [zero_sub]
      rw [Int.toNat_of_nonneg (by omega : (0 : ℤ) ≤ -k)]
      ring
    simp only [iritaniChernMultiplier, hk0, ↓reduceIte]
    rw [← hcard]
    generalize Finset.Ioc k 0 = s
    induction s using Finset.induction with
    | empty =>
      simp only [Finset.prod_empty, Finset.card_empty, Nat.cast_zero, zero_mul, Units.val_one,
        Subring.coe_one]
      exact SetLike.one_mem_graded (localizedBorelLoopDegree Y ℂ)
    | insert a s ha ih =>
      rw [Finset.prod_insert ha]
      simp only [Units.val_mul, Subring.coe_mul]
      have hcard2 : (((insert a s).card : ℤ)) * d0 = d0 + (s.card : ℤ) * d0 := by
        rw [Finset.card_insert_of_notMem ha]
        push_cast
        ring
      rw [hcard2]
      exact SetLike.mul_mem_graded (hfac a) ih
  · by_cases hk00 : k = 0
    · subst hk00
      have h1 : (iritaniChernMultiplier (R := Subring.center (LocalizedBorelLoopCohomology Y ℂ)) factor 0).1.1 = 1 := by
        rfl
      rw [h1]
      simpa using SetLike.one_mem_graded (localizedBorelLoopDegree Y ℂ)
    · have hcard : ((Finset.Ioc 0 k).card : ℤ) * d0 = k * d0 := by
        rw [Int.card_Ioc]
        simp only [sub_zero]
        rw [Int.toNat_of_nonneg (by omega : (0 : ℤ) ≤ k)]
      simp only [iritaniChernMultiplier, hk0, hk00, ↓reduceIte]
      rw [← hcard]
      generalize Finset.Ioc 0 k = s
      induction s using Finset.induction with
      | empty =>
        simp only [Finset.prod_empty, Finset.card_empty, Nat.cast_zero, zero_mul, neg_zero,
          inv_one, Units.val_one, Subring.coe_one]
        exact SetLike.one_mem_graded (localizedBorelLoopDegree Y ℂ)
      | insert a s ha ih =>
        rw [Finset.prod_insert ha]
        simp only [mul_inv_rev, Units.val_mul, Subring.coe_mul]
        have hcard2 : (-(((insert a s).card : ℤ) * d0)) =
            (-((s.card : ℤ) * d0)) + (-d0) := by
          rw [Finset.card_insert_of_notMem ha]
          push_cast
          ring
        rw [hcard2]
        exact SetLike.mul_mem_graded ih (hfacInv a)

/-- The `X`-fixed component of the pure cocharacter shift on localized Borel loop
cohomology: restrict, translate by `k`, multiply by the Chern multiplier, and include
back through localization. -/
def masterBulkShiftComponentX (k : ℤ) :
    letI := masterTargetMulAction g
    letI := masterTarget_continuousSMul g
    letI : MulAction ℂˣ (ComplexPoint X.over) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint X.over))
    letI : ContinuousSMul ℂˣ (ComplexPoint X.over) :=
      trivialTorusAction_continuousSMul (ComplexPoint X.over)
    letI : MulAction ℂˣ (ComplexPoint Zc[X.over, I]) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Zc[X.over, I]))
    letI : ContinuousSMul ℂˣ (ComplexPoint Zc[X.over, I]) :=
      trivialTorusAction_continuousSMul (ComplexPoint Zc[X.over, I])
    letI : MulAction ℂˣ (ComplexPoint Blc[X.over, I]) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Blc[X.over, I]))
    letI : ContinuousSMul ℂˣ (ComplexPoint Blc[X.over, I]) :=
      trivialTorusAction_continuousSMul (ComplexPoint Blc[X.over, I])
    L[X, I] →ₗ[ℂ] L[X, I] :=
  letI := masterTargetMulAction g
  letI := masterTarget_continuousSMul g
  letI : MulAction ℂˣ (ComplexPoint X.over) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint X.over))
  letI : ContinuousSMul ℂˣ (ComplexPoint X.over) :=
    trivialTorusAction_continuousSMul (ComplexPoint X.over)
  letI : MulAction ℂˣ (ComplexPoint Zc[X.over, I]) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Zc[X.over, I]))
  letI : ContinuousSMul ℂˣ (ComplexPoint Zc[X.over, I]) :=
    trivialTorusAction_continuousSMul (ComplexPoint Zc[X.over, I])
  letI : MulAction ℂˣ (ComplexPoint Blc[X.over, I]) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Blc[X.over, I]))
  letI : ContinuousSMul ℂˣ (ComplexPoint Blc[X.over, I]) :=
    trivialTorusAction_continuousSMul (ComplexPoint Blc[X.over, I])
  ((masterBorelRestrictionEquiv X.over I r hr hcodim g).restrictScalars ℂ).symm.toLinearMap.comp
    ((LinearMap.prod LinearMap.id 0).comp
      ((LinearMap.mul ℂ _
        ((iritaniChernMultiplier
          (R := Subring.center (LocalizedBorelLoopCohomology (ComplexPoint X.over) ℂ))
          (fun c => (masterNormalFactors_central_and_isUnit X.over I r hr hcodim g c).1.choose_spec.unit)
          k).1.1)).comp
        ((localizedBorelTranslate (ComplexPoint X.over) (fun _ _ => rfl) k).toLinearMap.comp
          ((LinearMap.fst ℂ _ _).comp
            ((masterBorelRestrictionHom X.over I g).restrictScalars ℂ).toLinearMap))))

/-- The `Z`-fixed component of the pure cocharacter shift on localized Borel loop
cohomology. -/
def masterBulkShiftComponentZ (k : ℤ) :
    letI := masterTargetMulAction g
    letI := masterTarget_continuousSMul g
    letI : MulAction ℂˣ (ComplexPoint X.over) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint X.over))
    letI : ContinuousSMul ℂˣ (ComplexPoint X.over) :=
      trivialTorusAction_continuousSMul (ComplexPoint X.over)
    letI : MulAction ℂˣ (ComplexPoint Zc[X.over, I]) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Zc[X.over, I]))
    letI : ContinuousSMul ℂˣ (ComplexPoint Zc[X.over, I]) :=
      trivialTorusAction_continuousSMul (ComplexPoint Zc[X.over, I])
    letI : MulAction ℂˣ (ComplexPoint Blc[X.over, I]) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Blc[X.over, I]))
    letI : ContinuousSMul ℂˣ (ComplexPoint Blc[X.over, I]) :=
      trivialTorusAction_continuousSMul (ComplexPoint Blc[X.over, I])
    L[X, I] →ₗ[ℂ] L[X, I] :=
  letI := masterTargetMulAction g
  letI := masterTarget_continuousSMul g
  letI : MulAction ℂˣ (ComplexPoint X.over) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint X.over))
  letI : ContinuousSMul ℂˣ (ComplexPoint X.over) :=
    trivialTorusAction_continuousSMul (ComplexPoint X.over)
  letI : MulAction ℂˣ (ComplexPoint Zc[X.over, I]) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Zc[X.over, I]))
  letI : ContinuousSMul ℂˣ (ComplexPoint Zc[X.over, I]) :=
    trivialTorusAction_continuousSMul (ComplexPoint Zc[X.over, I])
  letI : MulAction ℂˣ (ComplexPoint Blc[X.over, I]) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Blc[X.over, I]))
  letI : ContinuousSMul ℂˣ (ComplexPoint Blc[X.over, I]) :=
    trivialTorusAction_continuousSMul (ComplexPoint Blc[X.over, I])
  ((masterBorelRestrictionEquiv X.over I r hr hcodim g).restrictScalars ℂ).symm.toLinearMap.comp
    ((LinearMap.prod 0
      (LinearMap.prod LinearMap.id 0)).comp
      ((LinearMap.mul ℂ _
        (((iritaniChernMultiplier
          (R := Subring.center (LocalizedBorelLoopCohomology (ComplexPoint Zc[X.over, I]) ℂ))
          (fun c => (masterNormalFactors_central_and_isUnit X.over I r hr hcodim g c).2.1.choose_spec.unit)
          k).1.1) *
        ((iritaniChernMultiplier
          (R := Subring.center (LocalizedBorelLoopCohomology (ComplexPoint Zc[X.over, I]) ℂ))
          (fun c => (masterNormalFactors_central_and_isUnit X.over I r hr hcodim g c).2.2.1.choose_spec.unit)
          (-k)).1.1))).comp
        ((localizedBorelTranslate (ComplexPoint Zc[X.over, I]) (fun _ _ => rfl) k).toLinearMap.comp
          ((LinearMap.fst ℂ _ _).comp ((LinearMap.snd ℂ _ _).comp
            ((masterBorelRestrictionHom X.over I g).restrictScalars ℂ).toLinearMap)))))

/-- The strict-transform component of the pure cocharacter shift on localized Borel loop
cohomology. -/
def masterBulkShiftComponentXt (k : ℤ) :
    letI := masterTargetMulAction g
    letI := masterTarget_continuousSMul g
    letI : MulAction ℂˣ (ComplexPoint X.over) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint X.over))
    letI : ContinuousSMul ℂˣ (ComplexPoint X.over) :=
      trivialTorusAction_continuousSMul (ComplexPoint X.over)
    letI : MulAction ℂˣ (ComplexPoint Zc[X.over, I]) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Zc[X.over, I]))
    letI : ContinuousSMul ℂˣ (ComplexPoint Zc[X.over, I]) :=
      trivialTorusAction_continuousSMul (ComplexPoint Zc[X.over, I])
    letI : MulAction ℂˣ (ComplexPoint Blc[X.over, I]) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Blc[X.over, I]))
    letI : ContinuousSMul ℂˣ (ComplexPoint Blc[X.over, I]) :=
      trivialTorusAction_continuousSMul (ComplexPoint Blc[X.over, I])
    L[X, I] →ₗ[ℂ] L[X, I] :=
  letI := masterTargetMulAction g
  letI := masterTarget_continuousSMul g
  letI : MulAction ℂˣ (ComplexPoint X.over) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint X.over))
  letI : ContinuousSMul ℂˣ (ComplexPoint X.over) :=
    trivialTorusAction_continuousSMul (ComplexPoint X.over)
  letI : MulAction ℂˣ (ComplexPoint Zc[X.over, I]) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Zc[X.over, I]))
  letI : ContinuousSMul ℂˣ (ComplexPoint Zc[X.over, I]) :=
    trivialTorusAction_continuousSMul (ComplexPoint Zc[X.over, I])
  letI : MulAction ℂˣ (ComplexPoint Blc[X.over, I]) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Blc[X.over, I]))
  letI : ContinuousSMul ℂˣ (ComplexPoint Blc[X.over, I]) :=
    trivialTorusAction_continuousSMul (ComplexPoint Blc[X.over, I])
  ((masterBorelRestrictionEquiv X.over I r hr hcodim g).restrictScalars ℂ).symm.toLinearMap.comp
    ((LinearMap.prod 0
      (LinearMap.prod 0 LinearMap.id)).comp
      ((LinearMap.mul ℂ _
        ((iritaniChernMultiplier
          (R := Subring.center (LocalizedBorelLoopCohomology (ComplexPoint Blc[X.over, I]) ℂ))
          (fun c => (masterNormalFactors_central_and_isUnit X.over I r hr hcodim g c).2.2.2.choose_spec.unit)
          (-k)).1.1)).comp
        ((localizedBorelTranslate (ComplexPoint Blc[X.over, I]) (fun _ _ => rfl) k).toLinearMap.comp
          ((LinearMap.snd ℂ _ _).comp ((LinearMap.snd ℂ _ _).comp
            ((masterBorelRestrictionHom X.over I g).restrictScalars ℂ).toLinearMap)))))


/-- Evaluation of the X component map. -/
theorem masterBulkShiftComponentX_apply :
    letI := masterTargetMulAction g
    letI := masterTarget_continuousSMul g
    letI : MulAction ℂˣ (ComplexPoint X.over) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint X.over))
    letI : ContinuousSMul ℂˣ (ComplexPoint X.over) :=
    trivialTorusAction_continuousSMul (ComplexPoint X.over)
    letI : MulAction ℂˣ (ComplexPoint Zc[X.over, I]) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Zc[X.over, I]))
    letI : ContinuousSMul ℂˣ (ComplexPoint Zc[X.over, I]) :=
    trivialTorusAction_continuousSMul (ComplexPoint Zc[X.over, I])
    letI : MulAction ℂˣ (ComplexPoint Blc[X.over, I]) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Blc[X.over, I]))
    letI : ContinuousSMul ℂˣ (ComplexPoint Blc[X.over, I]) :=
    trivialTorusAction_continuousSMul (ComplexPoint Blc[X.over, I])
    ∀ (k : ℤ) (u : L[X, I]),
      masterBulkShiftComponentX X I r hr hcodim g k u =
        (masterBorelRestrictionEquiv X.over I r hr hcodim g).symm (((iritaniChernMultiplier
          (R := Subring.center (LocalizedBorelLoopCohomology (ComplexPoint X.over) ℂ))
          (fun c => (masterNormalFactors_central_and_isUnit X.over I r hr hcodim g c).1.choose_spec.unit)
          k).1.1) *
        localizedBorelTranslate (ComplexPoint X.over) (fun _ _ => rfl) k
          ((masterBorelRestrictionHom X.over I g u).1), 0, 0) := by
  letI := masterTargetMulAction g
  letI := masterTarget_continuousSMul g
  letI : MulAction ℂˣ (ComplexPoint X.over) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint X.over))
  letI : ContinuousSMul ℂˣ (ComplexPoint X.over) :=
    trivialTorusAction_continuousSMul (ComplexPoint X.over)
  letI : MulAction ℂˣ (ComplexPoint Zc[X.over, I]) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Zc[X.over, I]))
  letI : ContinuousSMul ℂˣ (ComplexPoint Zc[X.over, I]) :=
    trivialTorusAction_continuousSMul (ComplexPoint Zc[X.over, I])
  letI : MulAction ℂˣ (ComplexPoint Blc[X.over, I]) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Blc[X.over, I]))
  letI : ContinuousSMul ℂˣ (ComplexPoint Blc[X.over, I]) :=
    trivialTorusAction_continuousSMul (ComplexPoint Blc[X.over, I])
  intro k u
  rfl

/-- Evaluation of the Z component map. -/
theorem masterBulkShiftComponentZ_apply :
    letI := masterTargetMulAction g
    letI := masterTarget_continuousSMul g
    letI : MulAction ℂˣ (ComplexPoint X.over) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint X.over))
    letI : ContinuousSMul ℂˣ (ComplexPoint X.over) :=
    trivialTorusAction_continuousSMul (ComplexPoint X.over)
    letI : MulAction ℂˣ (ComplexPoint Zc[X.over, I]) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Zc[X.over, I]))
    letI : ContinuousSMul ℂˣ (ComplexPoint Zc[X.over, I]) :=
    trivialTorusAction_continuousSMul (ComplexPoint Zc[X.over, I])
    letI : MulAction ℂˣ (ComplexPoint Blc[X.over, I]) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Blc[X.over, I]))
    letI : ContinuousSMul ℂˣ (ComplexPoint Blc[X.over, I]) :=
    trivialTorusAction_continuousSMul (ComplexPoint Blc[X.over, I])
    ∀ (k : ℤ) (u : L[X, I]),
      masterBulkShiftComponentZ X I r hr hcodim g k u =
        (masterBorelRestrictionEquiv X.over I r hr hcodim g).symm (0,
     (((iritaniChernMultiplier
          (R := Subring.center (LocalizedBorelLoopCohomology (ComplexPoint Zc[X.over, I]) ℂ))
          (fun c => (masterNormalFactors_central_and_isUnit X.over I r hr hcodim g c).2.1.choose_spec.unit)
          k).1.1) *
        ((iritaniChernMultiplier
          (R := Subring.center (LocalizedBorelLoopCohomology (ComplexPoint Zc[X.over, I]) ℂ))
          (fun c => (masterNormalFactors_central_and_isUnit X.over I r hr hcodim g c).2.2.1.choose_spec.unit)
          (-k)).1.1)) *
        localizedBorelTranslate (ComplexPoint Zc[X.over, I]) (fun _ _ => rfl) k
          ((masterBorelRestrictionHom X.over I g u).2.1), 0) := by
  letI := masterTargetMulAction g
  letI := masterTarget_continuousSMul g
  letI : MulAction ℂˣ (ComplexPoint X.over) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint X.over))
  letI : ContinuousSMul ℂˣ (ComplexPoint X.over) :=
    trivialTorusAction_continuousSMul (ComplexPoint X.over)
  letI : MulAction ℂˣ (ComplexPoint Zc[X.over, I]) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Zc[X.over, I]))
  letI : ContinuousSMul ℂˣ (ComplexPoint Zc[X.over, I]) :=
    trivialTorusAction_continuousSMul (ComplexPoint Zc[X.over, I])
  letI : MulAction ℂˣ (ComplexPoint Blc[X.over, I]) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Blc[X.over, I]))
  letI : ContinuousSMul ℂˣ (ComplexPoint Blc[X.over, I]) :=
    trivialTorusAction_continuousSMul (ComplexPoint Blc[X.over, I])
  intro k u
  rfl

/-- Evaluation of the Xt component map. -/
theorem masterBulkShiftComponentXt_apply :
    letI := masterTargetMulAction g
    letI := masterTarget_continuousSMul g
    letI : MulAction ℂˣ (ComplexPoint X.over) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint X.over))
    letI : ContinuousSMul ℂˣ (ComplexPoint X.over) :=
    trivialTorusAction_continuousSMul (ComplexPoint X.over)
    letI : MulAction ℂˣ (ComplexPoint Zc[X.over, I]) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Zc[X.over, I]))
    letI : ContinuousSMul ℂˣ (ComplexPoint Zc[X.over, I]) :=
    trivialTorusAction_continuousSMul (ComplexPoint Zc[X.over, I])
    letI : MulAction ℂˣ (ComplexPoint Blc[X.over, I]) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Blc[X.over, I]))
    letI : ContinuousSMul ℂˣ (ComplexPoint Blc[X.over, I]) :=
    trivialTorusAction_continuousSMul (ComplexPoint Blc[X.over, I])
    ∀ (k : ℤ) (u : L[X, I]),
      masterBulkShiftComponentXt X I r hr hcodim g k u =
        (masterBorelRestrictionEquiv X.over I r hr hcodim g).symm (0, 0,
     ((iritaniChernMultiplier
          (R := Subring.center (LocalizedBorelLoopCohomology (ComplexPoint Blc[X.over, I]) ℂ))
          (fun c => (masterNormalFactors_central_and_isUnit X.over I r hr hcodim g c).2.2.2.choose_spec.unit)
          (-k)).1.1) *
        localizedBorelTranslate (ComplexPoint Blc[X.over, I]) (fun _ _ => rfl) k
          ((masterBorelRestrictionHom X.over I g u).2.2)) := by
  letI := masterTargetMulAction g
  letI := masterTarget_continuousSMul g
  letI : MulAction ℂˣ (ComplexPoint X.over) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint X.over))
  letI : ContinuousSMul ℂˣ (ComplexPoint X.over) :=
    trivialTorusAction_continuousSMul (ComplexPoint X.over)
  letI : MulAction ℂˣ (ComplexPoint Zc[X.over, I]) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Zc[X.over, I]))
  letI : ContinuousSMul ℂˣ (ComplexPoint Zc[X.over, I]) :=
    trivialTorusAction_continuousSMul (ComplexPoint Zc[X.over, I])
  letI : MulAction ℂˣ (ComplexPoint Blc[X.over, I]) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Blc[X.over, I]))
  letI : ContinuousSMul ℂˣ (ComplexPoint Blc[X.over, I]) :=
    trivialTorusAction_continuousSMul (ComplexPoint Blc[X.over, I])
  intro k u
  rfl

/-- Restriction to the three fixed components preserves localized loop degree. -/
theorem masterBorelRestrictionHom_mem_degree :
    letI := masterTargetMulAction g
    letI := masterTarget_continuousSMul g
    letI : MulAction ℂˣ (ComplexPoint X.over) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint X.over))
    letI : ContinuousSMul ℂˣ (ComplexPoint X.over) :=
      trivialTorusAction_continuousSMul (ComplexPoint X.over)
    letI : MulAction ℂˣ (ComplexPoint Zc[X.over, I]) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Zc[X.over, I]))
    letI : ContinuousSMul ℂˣ (ComplexPoint Zc[X.over, I]) :=
      trivialTorusAction_continuousSMul (ComplexPoint Zc[X.over, I])
    letI : MulAction ℂˣ (ComplexPoint Blc[X.over, I]) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Blc[X.over, I]))
    letI : ContinuousSMul ℂˣ (ComplexPoint Blc[X.over, I]) :=
      trivialTorusAction_continuousSMul (ComplexPoint Blc[X.over, I])
    ∀ (v : ℤ) (u : L[X, I]), u ∈ localizedBorelLoopDegree F[X, I] ℂ v →
      (masterBorelRestrictionHom X.over I g u).1 ∈
        localizedBorelLoopDegree (ComplexPoint X.over) ℂ v ∧
      (masterBorelRestrictionHom X.over I g u).2.1 ∈
        localizedBorelLoopDegree (ComplexPoint Zc[X.over, I]) ℂ v ∧
      (masterBorelRestrictionHom X.over I g u).2.2 ∈
        localizedBorelLoopDegree (ComplexPoint Blc[X.over, I]) ℂ v := by
  letI := masterTargetMulAction g
  letI := masterTarget_continuousSMul g
  letI : MulAction ℂˣ (ComplexPoint X.over) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint X.over))
  letI : ContinuousSMul ℂˣ (ComplexPoint X.over) :=
    trivialTorusAction_continuousSMul (ComplexPoint X.over)
  letI : MulAction ℂˣ (ComplexPoint Zc[X.over, I]) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Zc[X.over, I]))
  letI : ContinuousSMul ℂˣ (ComplexPoint Zc[X.over, I]) :=
    trivialTorusAction_continuousSMul (ComplexPoint Zc[X.over, I])
  letI : MulAction ℂˣ (ComplexPoint Blc[X.over, I]) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Blc[X.over, I]))
  letI : ContinuousSMul ℂˣ (ComplexPoint Blc[X.over, I]) :=
    trivialTorusAction_continuousSMul (ComplexPoint Blc[X.over, I])
  intro v u hu
  letI : ModObj (Grp.X T) (masterBlowup X.over I) := g.action
  letI : MulAction (𝟙_ (Over (Spec (CommRingCat.of ℂ))) ⟶ Grp.X T) (ComplexPoint (masterBlowup X.over I)) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over (Spec (CommRingCat.of ℂ))))
  letI : MulAction ℂˣ (ComplexPoint (masterBlowup X.over I)) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  letI : ContinuousSMul ℂˣ (ComplexPoint (masterBlowup X.over I)) :=
    complexPoint_continuousSMul (masterBlowup X.over I)
  have hu2 : u ∈ localizedBorelLoopDegree (ComplexPoint (masterBlowup X.over I)) ℂ v := hu
  have he := masterBorelRestrictionHom_apply X.over I g u
  rw [he]
  exact ⟨localizedBorelPullback_mem_degree _ _ v u hu2,
    localizedBorelPullback_mem_degree _ _ v u hu2,
    localizedBorelPullback_mem_degree _ _ v u hu2⟩

/-- The inverse of restriction to the fixed components takes a triple of homogeneous
elements of one loop degree to a homogeneous element of that degree. -/
theorem masterBorelRestrictionEquiv_symm_mem_degree :
    letI := masterTargetMulAction g
    letI := masterTarget_continuousSMul g
    letI : MulAction ℂˣ (ComplexPoint X.over) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint X.over))
    letI : ContinuousSMul ℂˣ (ComplexPoint X.over) :=
      trivialTorusAction_continuousSMul (ComplexPoint X.over)
    letI : MulAction ℂˣ (ComplexPoint Zc[X.over, I]) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Zc[X.over, I]))
    letI : ContinuousSMul ℂˣ (ComplexPoint Zc[X.over, I]) :=
      trivialTorusAction_continuousSMul (ComplexPoint Zc[X.over, I])
    letI : MulAction ℂˣ (ComplexPoint Blc[X.over, I]) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Blc[X.over, I]))
    letI : ContinuousSMul ℂˣ (ComplexPoint Blc[X.over, I]) :=
      trivialTorusAction_continuousSMul (ComplexPoint Blc[X.over, I])
    ∀ (d : ℤ)
      (a : LocalizedBorelLoopCohomology (ComplexPoint X.over) ℂ)
      (b : LocalizedBorelLoopCohomology (ComplexPoint Zc[X.over, I]) ℂ)
      (c : LocalizedBorelLoopCohomology (ComplexPoint Blc[X.over, I]) ℂ),
      a ∈ localizedBorelLoopDegree (ComplexPoint X.over) ℂ d →
      b ∈ localizedBorelLoopDegree (ComplexPoint Zc[X.over, I]) ℂ d →
      c ∈ localizedBorelLoopDegree (ComplexPoint Blc[X.over, I]) ℂ d →
      (masterBorelRestrictionEquiv X.over I r hr hcodim g).symm (a, b, c) ∈
        localizedBorelLoopDegree F[X, I] ℂ d := by
  letI := masterTargetMulAction g
  letI := masterTarget_continuousSMul g
  letI : MulAction ℂˣ (ComplexPoint X.over) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint X.over))
  letI : ContinuousSMul ℂˣ (ComplexPoint X.over) :=
    trivialTorusAction_continuousSMul (ComplexPoint X.over)
  letI : MulAction ℂˣ (ComplexPoint Zc[X.over, I]) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Zc[X.over, I]))
  letI : ContinuousSMul ℂˣ (ComplexPoint Zc[X.over, I]) :=
    trivialTorusAction_continuousSMul (ComplexPoint Zc[X.over, I])
  letI : MulAction ℂˣ (ComplexPoint Blc[X.over, I]) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Blc[X.over, I]))
  letI : ContinuousSMul ℂˣ (ComplexPoint Blc[X.over, I]) :=
    trivialTorusAction_continuousSMul (ComplexPoint Blc[X.over, I])
  intro d a b c ha hb hc
  classical
  letI : DirectSum.Decomposition (localizedBorelLoopDegree F[X, I] ℂ) :=
    DirectSum.IsInternal.chooseDecomposition (localizedBorelLoopDegree F[X, I] ℂ)
      (localizedBorelLoopDegree_isInternal F[X, I] ℂ)
  letI : DirectSum.Decomposition (localizedBorelLoopDegree (ComplexPoint X.over) ℂ) :=
    DirectSum.IsInternal.chooseDecomposition (localizedBorelLoopDegree (ComplexPoint X.over) ℂ)
      (localizedBorelLoopDegree_isInternal (ComplexPoint X.over) ℂ)
  letI : DirectSum.Decomposition (localizedBorelLoopDegree (ComplexPoint Zc[X.over, I]) ℂ) :=
    DirectSum.IsInternal.chooseDecomposition (localizedBorelLoopDegree (ComplexPoint Zc[X.over, I]) ℂ)
      (localizedBorelLoopDegree_isInternal (ComplexPoint Zc[X.over, I]) ℂ)
  letI : DirectSum.Decomposition (localizedBorelLoopDegree (ComplexPoint Blc[X.over, I]) ℂ) :=
    DirectSum.IsInternal.chooseDecomposition (localizedBorelLoopDegree (ComplexPoint Blc[X.over, I]) ℂ)
      (localizedBorelLoopDegree_isInternal (ComplexPoint Blc[X.over, I]) ℂ)
  have hdecomp_sum : ∀ {Y : Type} [TopologicalSpace Y] [MulAction ℂˣ Y] [ContinuousSMul ℂˣ Y]
      [DirectSum.Decomposition (localizedBorelLoopDegree Y ℂ)]
      (s : Finset ℤ) (yy : ℤ → LocalizedBorelLoopCohomology Y ℂ),
      DirectSum.decompose (localizedBorelLoopDegree Y ℂ) (∑ v ∈ s, yy v) =
        ∑ v ∈ s, DirectSum.decompose (localizedBorelLoopDegree Y ℂ) (yy v) := by
    intro Y _ _ _ _ s yy
    induction s using Finset.induction with
    | empty => simp
    | insert x s hx ih =>
      rw [Finset.sum_insert hx, Finset.sum_insert hx, DirectSum.decompose_add, ih]
  set y := (masterBorelRestrictionEquiv X.over I r hr hcodim g).symm (a, b, c) with hy
  have hey : masterBorelRestrictionHom X.over I g y = (a, b, c) := by
    rw [← masterBorelRestrictionEquiv_apply X.over I r hr hcodim g, AlgEquiv.apply_symm_apply]
  have hforward : ∀ (w : ℤ) (z : L[X, I]), z ∈ localizedBorelLoopDegree F[X, I] ℂ w →
      (masterBorelRestrictionHom X.over I g z).1 ∈
        localizedBorelLoopDegree (ComplexPoint X.over) ℂ w ∧
      (masterBorelRestrictionHom X.over I g z).2.1 ∈
        localizedBorelLoopDegree (ComplexPoint Zc[X.over, I]) ℂ w ∧
      (masterBorelRestrictionHom X.over I g z).2.2 ∈
        localizedBorelLoopDegree (ComplexPoint Blc[X.over, I]) ℂ w :=
    fun w z hz => masterBorelRestrictionHom_mem_degree (X := X) (I := I) (r := r) (hr := hr)
      (hcodim := hcodim) (g := g) (ω := ω) (degree := degree) w z hz
  have hcomp_gen : ∀ {Y : Type} [TopologicalSpace Y] [MulAction ℂˣ Y] [ContinuousSMul ℂˣ Y]
      [DirectSum.Decomposition (localizedBorelLoopDegree Y ℂ)]
      (pr : L[X, I] → LocalizedBorelLoopCohomology Y ℂ)
      (hpr : ∀ w z, z ∈ localizedBorelLoopDegree F[X, I] ℂ w →
        pr z ∈ localizedBorelLoopDegree Y ℂ w)
      (t : LocalizedBorelLoopCohomology Y ℂ) (ht : t ∈ localizedBorelLoopDegree Y ℂ d)
      (v : ℤ) (hv : v ∈ (DirectSum.decompose (localizedBorelLoopDegree F[X, I] ℂ) y).support)
      (hvne : v ≠ d)
      (htsum : t = ∑ w ∈ (DirectSum.decompose (localizedBorelLoopDegree F[X, I] ℂ) y).support,
        pr ((DirectSum.decompose (localizedBorelLoopDegree F[X, I] ℂ) y w :
          L[X, I]))),
      pr ((DirectSum.decompose (localizedBorelLoopDegree F[X, I] ℂ) y v : L[X, I])) = 0 := by
    intro Y _ _ _ _ pr hpr t ht v hv hvne htsum
    have hmem : ∀ w, pr ((DirectSum.decompose (localizedBorelLoopDegree F[X, I] ℂ) y w :
        L[X, I])) ∈ localizedBorelLoopDegree Y ℂ w :=
      fun w => hpr w _ (DirectSum.decompose (localizedBorelLoopDegree F[X, I] ℂ) y w).2
    have hdec : ((DirectSum.decompose (localizedBorelLoopDegree Y ℂ) t v :
        LocalizedBorelLoopCohomology Y ℂ)) =
        pr ((DirectSum.decompose (localizedBorelLoopDegree F[X, I] ℂ) y v : L[X, I])) := by
      have h1 : DirectSum.decompose (localizedBorelLoopDegree Y ℂ) t =
          ∑ w ∈ (DirectSum.decompose (localizedBorelLoopDegree F[X, I] ℂ) y).support,
            DirectSum.decompose (localizedBorelLoopDegree Y ℂ)
              (pr ((DirectSum.decompose (localizedBorelLoopDegree F[X, I] ℂ) y w : L[X, I]))) := by
        rw [htsum, hdecomp_sum]
      rw [h1, DirectSum.sum_apply, Finset.sum_eq_single v]
      · have hcoe : DirectSum.decompose (localizedBorelLoopDegree Y ℂ)
            (pr ((DirectSum.decompose (localizedBorelLoopDegree F[X, I] ℂ) y v : L[X, I]))) =
            DirectSum.of (fun k => ↥(localizedBorelLoopDegree Y ℂ k)) v
              ⟨pr ((DirectSum.decompose (localizedBorelLoopDegree F[X, I] ℂ) y v : L[X, I])),
                hmem v⟩ :=
          DirectSum.decompose_coe (localizedBorelLoopDegree Y ℂ) ⟨_, hmem v⟩
        rw [hcoe, DirectSum.of_eq_same]
      · intro w _ hwv
        have hcoe : DirectSum.decompose (localizedBorelLoopDegree Y ℂ)
            (pr ((DirectSum.decompose (localizedBorelLoopDegree F[X, I] ℂ) y w : L[X, I]))) =
            DirectSum.of (fun k => ↥(localizedBorelLoopDegree Y ℂ k)) w
              ⟨pr ((DirectSum.decompose (localizedBorelLoopDegree F[X, I] ℂ) y w : L[X, I])),
                hmem w⟩ :=
          DirectSum.decompose_coe (localizedBorelLoopDegree Y ℂ) ⟨_, hmem w⟩
        rw [hcoe, DirectSum.of_eq_of_ne _ _ _ (Ne.symm hwv)]
      · intro hv'; exact absurd hv hv'
    have hdec0 : ((DirectSum.decompose (localizedBorelLoopDegree Y ℂ) t v :
        LocalizedBorelLoopCohomology Y ℂ)) = 0 := by
      have hcoe : DirectSum.decompose (localizedBorelLoopDegree Y ℂ) t =
          DirectSum.of (fun k => ↥(localizedBorelLoopDegree Y ℂ k)) d ⟨t, ht⟩ :=
        DirectSum.decompose_coe (localizedBorelLoopDegree Y ℂ) ⟨t, ht⟩
      rw [hcoe, DirectSum.of_eq_of_ne _ _ _ hvne]
      rfl
    rw [hdec0] at hdec
    exact hdec.symm
  have hsum_y : y = ∑ w ∈ (DirectSum.decompose (localizedBorelLoopDegree F[X, I] ℂ) y).support,
      ((DirectSum.decompose (localizedBorelLoopDegree F[X, I] ℂ) y w : L[X, I])) :=
    (@DirectSum.sum_support_decompose _ _ _ _ _ _ _ (localizedBorelLoopDegree F[X, I] ℂ)
      (DirectSum.IsInternal.chooseDecomposition (localizedBorelLoopDegree F[X, I] ℂ)
        (localizedBorelLoopDegree_isInternal F[X, I] ℂ)) _ y).symm
  have hcomp0 : ∀ v ∈ (DirectSum.decompose (localizedBorelLoopDegree F[X, I] ℂ) y).support,
      v ≠ d → ((DirectSum.decompose (localizedBorelLoopDegree F[X, I] ℂ) y v : L[X, I])) = 0 := by
    intro v hv hvne
    have hprsum : ∀ {Y : Type} [TopologicalSpace Y] [MulAction ℂˣ Y] [ContinuousSMul ℂˣ Y]
        (pr : L[X, I] → LocalizedBorelLoopCohomology Y ℂ),
        (∀ u v : L[X, I], pr (u + v) = pr u + pr v) → pr 0 = 0 →
        ∀ (s : Finset ℤ) (yy : ℤ → L[X, I]),
        pr (∑ w ∈ s, yy w) = ∑ w ∈ s, pr (yy w) := by
      intro Y _ _ _ pr hadd h0 s yy
      induction s using Finset.induction with
      | empty => simp [h0]
      | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, hadd, ih]
    have htsum1 : a = ∑ w ∈ (DirectSum.decompose (localizedBorelLoopDegree F[X, I] ℂ) y).support,
        (masterBorelRestrictionHom X.over I g
          ((DirectSum.decompose (localizedBorelLoopDegree F[X, I] ℂ) y w : L[X, I]))).1 := by
      have hadd : ∀ u v : L[X, I],
          (masterBorelRestrictionHom X.over I g (u + v)).1 =
            (masterBorelRestrictionHom X.over I g u).1 +
              (masterBorelRestrictionHom X.over I g v).1 := by
        intro u v
        exact congrArg (fun p => p.1) (map_add (masterBorelRestrictionHom X.over I g) u v)
      have h0 : (masterBorelRestrictionHom X.over I g (0 : L[X, I])).1 = 0 :=
        congrArg (fun p => p.1) (map_zero (masterBorelRestrictionHom X.over I g))
      have h : (masterBorelRestrictionHom X.over I g y).1 =
          ∑ w ∈ (DirectSum.decompose (localizedBorelLoopDegree F[X, I] ℂ) y).support,
            (masterBorelRestrictionHom X.over I g
              ((DirectSum.decompose (localizedBorelLoopDegree F[X, I] ℂ) y w : L[X, I]))).1 := by
        nth_rewrite 1 [hsum_y]
        exact hprsum (fun z => (masterBorelRestrictionHom X.over I g z).1) hadd h0 _ _
      exact (congrArg Prod.fst hey).symm.trans h
    have htsum2 : b = ∑ w ∈ (DirectSum.decompose (localizedBorelLoopDegree F[X, I] ℂ) y).support,
        (masterBorelRestrictionHom X.over I g
          ((DirectSum.decompose (localizedBorelLoopDegree F[X, I] ℂ) y w : L[X, I]))).2.1 := by
      have hadd : ∀ u v : L[X, I],
          (masterBorelRestrictionHom X.over I g (u + v)).2.1 =
            (masterBorelRestrictionHom X.over I g u).2.1 +
              (masterBorelRestrictionHom X.over I g v).2.1 := by
        intro u v
        exact congrArg (fun p => p.2.1) (map_add (masterBorelRestrictionHom X.over I g) u v)
      have h0 : (masterBorelRestrictionHom X.over I g (0 : L[X, I])).2.1 = 0 :=
        congrArg (fun p => p.2.1) (map_zero (masterBorelRestrictionHom X.over I g))
      have h : (masterBorelRestrictionHom X.over I g y).2.1 =
          ∑ w ∈ (DirectSum.decompose (localizedBorelLoopDegree F[X, I] ℂ) y).support,
            (masterBorelRestrictionHom X.over I g
              ((DirectSum.decompose (localizedBorelLoopDegree F[X, I] ℂ) y w : L[X, I]))).2.1 := by
        nth_rewrite 1 [hsum_y]
        exact hprsum (fun z => (masterBorelRestrictionHom X.over I g z).2.1) hadd h0 _ _
      exact (congrArg (fun p => p.2.1) hey).symm.trans h
    have htsum3 : c = ∑ w ∈ (DirectSum.decompose (localizedBorelLoopDegree F[X, I] ℂ) y).support,
        (masterBorelRestrictionHom X.over I g
          ((DirectSum.decompose (localizedBorelLoopDegree F[X, I] ℂ) y w : L[X, I]))).2.2 := by
      have hadd : ∀ u v : L[X, I],
          (masterBorelRestrictionHom X.over I g (u + v)).2.2 =
            (masterBorelRestrictionHom X.over I g u).2.2 +
              (masterBorelRestrictionHom X.over I g v).2.2 := by
        intro u v
        exact congrArg (fun p => p.2.2) (map_add (masterBorelRestrictionHom X.over I g) u v)
      have h0 : (masterBorelRestrictionHom X.over I g (0 : L[X, I])).2.2 = 0 :=
        congrArg (fun p => p.2.2) (map_zero (masterBorelRestrictionHom X.over I g))
      have h : (masterBorelRestrictionHom X.over I g y).2.2 =
          ∑ w ∈ (DirectSum.decompose (localizedBorelLoopDegree F[X, I] ℂ) y).support,
            (masterBorelRestrictionHom X.over I g
              ((DirectSum.decompose (localizedBorelLoopDegree F[X, I] ℂ) y w : L[X, I]))).2.2 := by
        nth_rewrite 1 [hsum_y]
        exact hprsum (fun z => (masterBorelRestrictionHom X.over I g z).2.2) hadd h0 _ _
      exact (congrArg (fun p => p.2.2) hey).symm.trans h
    have hz1 : (masterBorelRestrictionHom X.over I g
        ((DirectSum.decompose (localizedBorelLoopDegree F[X, I] ℂ) y v : L[X, I]))).1 = 0 :=
      hcomp_gen (fun z => (masterBorelRestrictionHom X.over I g z).1)
        (fun w z hz => (hforward w z hz).1) a ha v hv hvne htsum1
    have hz2 : (masterBorelRestrictionHom X.over I g
        ((DirectSum.decompose (localizedBorelLoopDegree F[X, I] ℂ) y v : L[X, I]))).2.1 = 0 :=
      hcomp_gen (fun z => (masterBorelRestrictionHom X.over I g z).2.1)
        (fun w z hz => (hforward w z hz).2.1) b hb v hv hvne htsum2
    have hz3 : (masterBorelRestrictionHom X.over I g
        ((DirectSum.decompose (localizedBorelLoopDegree F[X, I] ℂ) y v : L[X, I]))).2.2 = 0 :=
      hcomp_gen (fun z => (masterBorelRestrictionHom X.over I g z).2.2)
        (fun w z hz => (hforward w z hz).2.2) c hc v hv hvne htsum3
    apply (masterBorelRestrictionHom_bijective X.over I r hr hcodim g).injective
    have hzero : masterBorelRestrictionHom X.over I g
        ((DirectSum.decompose (localizedBorelLoopDegree F[X, I] ℂ) y v : L[X, I])) = 0 :=
      Prod.ext hz1 (Prod.ext hz2 hz3)
    rw [hzero]
    exact (map_zero (masterBorelRestrictionHom X.over I g)).symm
  show y ∈ localizedBorelLoopDegree F[X, I] ℂ d
  rw [hsum_y]
  apply Submodule.sum_mem
  intro w hw
  by_cases hwd : w = d
  · subst hwd
    exact (DirectSum.decompose (localizedBorelLoopDegree F[X, I] ℂ) y w).2
  · rw [hcomp0 w hw hwd]
    exact (localizedBorelLoopDegree F[X, I] ℂ d).zero_mem

/-- The central Chern factor families of the three fixed components are homogeneous:
degrees `2`, `2r`, `2` and `2` per unit step. -/
theorem masterBulkShiftFactors_mem_degree :
    letI : MulAction ℂˣ (ComplexPoint X.over) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint X.over))
    letI : ContinuousSMul ℂˣ (ComplexPoint X.over) :=
      trivialTorusAction_continuousSMul (ComplexPoint X.over)
    letI : MulAction ℂˣ (ComplexPoint Zc[X.over, I]) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Zc[X.over, I]))
    letI : ContinuousSMul ℂˣ (ComplexPoint Zc[X.over, I]) :=
      trivialTorusAction_continuousSMul (ComplexPoint Zc[X.over, I])
    letI : MulAction ℂˣ (ComplexPoint Blc[X.over, I]) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Blc[X.over, I]))
    letI : ContinuousSMul ℂˣ (ComplexPoint Blc[X.over, I]) :=
      trivialTorusAction_continuousSMul (ComplexPoint Blc[X.over, I])
    (∀ c, ((masterNormalFactors_central_and_isUnit X.over I r hr hcodim g c).1.choose_spec.unit).1.1 ∈
      localizedBorelLoopDegree (ComplexPoint X.over) ℂ 2) ∧
    (∀ c, ((masterNormalFactors_central_and_isUnit X.over I r hr hcodim g c).2.1.choose_spec.unit).1.1 ∈
      localizedBorelLoopDegree (ComplexPoint Zc[X.over, I]) ℂ (2 * (r : ℤ))) ∧
    (∀ c, ((masterNormalFactors_central_and_isUnit X.over I r hr hcodim g c).2.2.1.choose_spec.unit).1.1 ∈
      localizedBorelLoopDegree (ComplexPoint Zc[X.over, I]) ℂ 2) ∧
    (∀ c, ((masterNormalFactors_central_and_isUnit X.over I r hr hcodim g c).2.2.2.choose_spec.unit).1.1 ∈
      localizedBorelLoopDegree (ComplexPoint Blc[X.over, I]) ℂ 2) := by
  obtain ⟨fX, fZN, fZP, fXt, hfXd, hfXeq, hfZNd, hfZNeq, hfZPd, hfZeq, hfXtd, hfXteq, -⟩ :=
    masterPureCocharacterFixedRestrictions_spec_components X.over I r hr hcodim g
      (masterBlowup_left X.over I ▸ ω) 0
      (0 : localizedRationalGiventalSpace X.over I r hr hcodim g (masterBlowup_left X.over I ▸ ω))
      ((iritaniGiventalShift X.over I r hr hcodim g (masterBlowup_left X.over I ▸ ω)
        ((masterCurveCoordinates X.over I r hr hcodim g).symm (MasterCurveCoordinate.mk 0 0 0 0))
        (0 : localizedRationalGiventalSpace X.over I r hr hcodim g
          (masterBlowup_left X.over I ▸ ω))).val)
      (masterPureCocharacterFixedRestrictions X.over I r hr hcodim g
        (masterBlowup_left X.over I ▸ ω) 0
        (0 : localizedRationalGiventalSpace X.over I r hr hcodim g
          (masterBlowup_left X.over I ▸ ω)))
  refine ⟨fun c => ?_, fun c => ?_, fun c => ?_, fun c => ?_⟩
  · have h := hfXd c
    rwa [hfXeq] at h
  · have h := hfZNd c
    rwa [hfZNeq] at h
  · have h := hfZPd c
    rwa [hfZeq] at h
  · have h := hfXtd c
    rwa [hfXteq] at h

/-- The X component map shifts localized loop degree by `-2k`. -/
theorem masterBulkShiftComponentX_mem_degree :
    letI := masterTargetMulAction g
    letI := masterTarget_continuousSMul g
    letI : MulAction ℂˣ (ComplexPoint X.over) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint X.over))
    letI : ContinuousSMul ℂˣ (ComplexPoint X.over) :=
      trivialTorusAction_continuousSMul (ComplexPoint X.over)
    letI : MulAction ℂˣ (ComplexPoint Zc[X.over, I]) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Zc[X.over, I]))
    letI : ContinuousSMul ℂˣ (ComplexPoint Zc[X.over, I]) :=
      trivialTorusAction_continuousSMul (ComplexPoint Zc[X.over, I])
    letI : MulAction ℂˣ (ComplexPoint Blc[X.over, I]) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Blc[X.over, I]))
    letI : ContinuousSMul ℂˣ (ComplexPoint Blc[X.over, I]) :=
      trivialTorusAction_continuousSMul (ComplexPoint Blc[X.over, I])
    ∀ (k v : ℤ) (u : L[X, I]), u ∈ localizedBorelLoopDegree F[X, I] ℂ v →
      masterBulkShiftComponentX X I r hr hcodim g k u ∈
        localizedBorelLoopDegree F[X, I] ℂ (v + (-2 * k)) := by
  letI := masterTargetMulAction g
  letI := masterTarget_continuousSMul g
  letI : MulAction ℂˣ (ComplexPoint X.over) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint X.over))
  letI : ContinuousSMul ℂˣ (ComplexPoint X.over) :=
    trivialTorusAction_continuousSMul (ComplexPoint X.over)
  letI : MulAction ℂˣ (ComplexPoint Zc[X.over, I]) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Zc[X.over, I]))
  letI : ContinuousSMul ℂˣ (ComplexPoint Zc[X.over, I]) :=
    trivialTorusAction_continuousSMul (ComplexPoint Zc[X.over, I])
  letI : MulAction ℂˣ (ComplexPoint Blc[X.over, I]) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Blc[X.over, I]))
  letI : ContinuousSMul ℂˣ (ComplexPoint Blc[X.over, I]) :=
    trivialTorusAction_continuousSMul (ComplexPoint Blc[X.over, I])
  intro k v u hu
  rw [masterBulkShiftComponentX_apply (X := X) (I := I) (r := r) (hr := hr) (hcodim := hcodim) (g := g) (ω := ω) (degree := degree)]
  have hfac := (masterBulkShiftFactors_mem_degree (X := X) (I := I) (r := r) (hr := hr)
    (hcodim := hcodim) (g := g) (ω := ω) (degree := degree)).1
  have hmult := iritaniChernMultiplier_mem_degree (X := X) (I := I) (r := r) (hr := hr)
    (hcodim := hcodim) (g := g) (ω := ω) (degree := degree)
    (factor := fun c => (masterNormalFactors_central_and_isUnit X.over I r hr hcodim g c).1.choose_spec.unit)
    (d0 := 2) (k := k) hfac
  have hrestr := (masterBorelRestrictionHom_mem_degree (X := X) (I := I) (r := r) (hr := hr)
    (hcodim := hcodim) (g := g) (ω := ω) (degree := degree) v u hu).1
  have htrans := localizedBorelTranslate_mem_degree (ComplexPoint X.over) (fun _ _ => rfl) k v _ hrestr
  have hmem := SetLike.mul_mem_graded hmult htrans
  rw [show (-(k * 2) + v) = v + (-2 * k) by ring] at hmem
  exact masterBorelRestrictionEquiv_symm_mem_degree (X := X) (I := I) (r := r) (hr := hr)
    (hcodim := hcodim) (g := g) (ω := ω) (degree := degree) (v + (-2 * k)) _ 0 0 hmem
    (localizedBorelLoopDegree (ComplexPoint Zc[X.over, I]) ℂ _).zero_mem
    (localizedBorelLoopDegree (ComplexPoint Blc[X.over, I]) ℂ _).zero_mem

/-- The Z component map shifts localized loop degree by `2k - 2kr`. -/
theorem masterBulkShiftComponentZ_mem_degree :
    letI := masterTargetMulAction g
    letI := masterTarget_continuousSMul g
    letI : MulAction ℂˣ (ComplexPoint X.over) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint X.over))
    letI : ContinuousSMul ℂˣ (ComplexPoint X.over) :=
      trivialTorusAction_continuousSMul (ComplexPoint X.over)
    letI : MulAction ℂˣ (ComplexPoint Zc[X.over, I]) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Zc[X.over, I]))
    letI : ContinuousSMul ℂˣ (ComplexPoint Zc[X.over, I]) :=
      trivialTorusAction_continuousSMul (ComplexPoint Zc[X.over, I])
    letI : MulAction ℂˣ (ComplexPoint Blc[X.over, I]) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Blc[X.over, I]))
    letI : ContinuousSMul ℂˣ (ComplexPoint Blc[X.over, I]) :=
      trivialTorusAction_continuousSMul (ComplexPoint Blc[X.over, I])
    ∀ (k v : ℤ) (u : L[X, I]), u ∈ localizedBorelLoopDegree F[X, I] ℂ v →
      masterBulkShiftComponentZ X I r hr hcodim g k u ∈
        localizedBorelLoopDegree F[X, I] ℂ (v + (2 * k - 2 * k * (r : ℤ))) := by
  letI := masterTargetMulAction g
  letI := masterTarget_continuousSMul g
  letI : MulAction ℂˣ (ComplexPoint X.over) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint X.over))
  letI : ContinuousSMul ℂˣ (ComplexPoint X.over) :=
    trivialTorusAction_continuousSMul (ComplexPoint X.over)
  letI : MulAction ℂˣ (ComplexPoint Zc[X.over, I]) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Zc[X.over, I]))
  letI : ContinuousSMul ℂˣ (ComplexPoint Zc[X.over, I]) :=
    trivialTorusAction_continuousSMul (ComplexPoint Zc[X.over, I])
  letI : MulAction ℂˣ (ComplexPoint Blc[X.over, I]) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Blc[X.over, I]))
  letI : ContinuousSMul ℂˣ (ComplexPoint Blc[X.over, I]) :=
    trivialTorusAction_continuousSMul (ComplexPoint Blc[X.over, I])
  intro k v u hu
  rw [masterBulkShiftComponentZ_apply (X := X) (I := I) (r := r) (hr := hr) (hcodim := hcodim) (g := g) (ω := ω) (degree := degree)]
  have hfac := masterBulkShiftFactors_mem_degree (X := X) (I := I) (r := r) (hr := hr)
    (hcodim := hcodim) (g := g) (ω := ω) (degree := degree)
  have hmultA := iritaniChernMultiplier_mem_degree (X := X) (I := I) (r := r) (hr := hr)
    (hcodim := hcodim) (g := g) (ω := ω) (degree := degree)
    (factor := fun c => (masterNormalFactors_central_and_isUnit X.over I r hr hcodim g c).2.1.choose_spec.unit)
    (d0 := 2 * (r : ℤ)) (k := k) hfac.2.1
  have hmultB := iritaniChernMultiplier_mem_degree (X := X) (I := I) (r := r) (hr := hr)
    (hcodim := hcodim) (g := g) (ω := ω) (degree := degree)
    (factor := fun c => (masterNormalFactors_central_and_isUnit X.over I r hr hcodim g c).2.2.1.choose_spec.unit)
    (d0 := 2) (k := -k) hfac.2.2.1
  have hrestr := (masterBorelRestrictionHom_mem_degree (X := X) (I := I) (r := r) (hr := hr)
    (hcodim := hcodim) (g := g) (ω := ω) (degree := degree) v u hu).2.1
  have htrans := localizedBorelTranslate_mem_degree (ComplexPoint Zc[X.over, I]) (fun _ _ => rfl) k v _ hrestr
  have hmem := SetLike.mul_mem_graded (SetLike.mul_mem_graded hmultA hmultB) htrans
  rw [show (-(k * (2 * (r : ℤ))) + -((-k) * 2)) + v = v + (2 * k - 2 * k * (r : ℤ)) by ring] at hmem
  exact masterBorelRestrictionEquiv_symm_mem_degree (X := X) (I := I) (r := r) (hr := hr)
    (hcodim := hcodim) (g := g) (ω := ω) (degree := degree) (v + (2 * k - 2 * k * (r : ℤ))) 0 _ 0
    (localizedBorelLoopDegree (ComplexPoint X.over) ℂ _).zero_mem hmem
    (localizedBorelLoopDegree (ComplexPoint Blc[X.over, I]) ℂ _).zero_mem

/-- The strict-transform component map shifts localized loop degree by `2k`. -/
theorem masterBulkShiftComponentXt_mem_degree :
    letI := masterTargetMulAction g
    letI := masterTarget_continuousSMul g
    letI : MulAction ℂˣ (ComplexPoint X.over) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint X.over))
    letI : ContinuousSMul ℂˣ (ComplexPoint X.over) :=
      trivialTorusAction_continuousSMul (ComplexPoint X.over)
    letI : MulAction ℂˣ (ComplexPoint Zc[X.over, I]) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Zc[X.over, I]))
    letI : ContinuousSMul ℂˣ (ComplexPoint Zc[X.over, I]) :=
      trivialTorusAction_continuousSMul (ComplexPoint Zc[X.over, I])
    letI : MulAction ℂˣ (ComplexPoint Blc[X.over, I]) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Blc[X.over, I]))
    letI : ContinuousSMul ℂˣ (ComplexPoint Blc[X.over, I]) :=
      trivialTorusAction_continuousSMul (ComplexPoint Blc[X.over, I])
    ∀ (k v : ℤ) (u : L[X, I]), u ∈ localizedBorelLoopDegree F[X, I] ℂ v →
      masterBulkShiftComponentXt X I r hr hcodim g k u ∈
        localizedBorelLoopDegree F[X, I] ℂ (v + (2 * k)) := by
  letI := masterTargetMulAction g
  letI := masterTarget_continuousSMul g
  letI : MulAction ℂˣ (ComplexPoint X.over) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint X.over))
  letI : ContinuousSMul ℂˣ (ComplexPoint X.over) :=
    trivialTorusAction_continuousSMul (ComplexPoint X.over)
  letI : MulAction ℂˣ (ComplexPoint Zc[X.over, I]) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Zc[X.over, I]))
  letI : ContinuousSMul ℂˣ (ComplexPoint Zc[X.over, I]) :=
    trivialTorusAction_continuousSMul (ComplexPoint Zc[X.over, I])
  letI : MulAction ℂˣ (ComplexPoint Blc[X.over, I]) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Blc[X.over, I]))
  letI : ContinuousSMul ℂˣ (ComplexPoint Blc[X.over, I]) :=
    trivialTorusAction_continuousSMul (ComplexPoint Blc[X.over, I])
  intro k v u hu
  rw [masterBulkShiftComponentXt_apply (X := X) (I := I) (r := r) (hr := hr) (hcodim := hcodim) (g := g) (ω := ω) (degree := degree)]
  have hfac := (masterBulkShiftFactors_mem_degree (X := X) (I := I) (r := r) (hr := hr)
    (hcodim := hcodim) (g := g) (ω := ω) (degree := degree)).2.2.2
  have hmult := iritaniChernMultiplier_mem_degree (X := X) (I := I) (r := r) (hr := hr)
    (hcodim := hcodim) (g := g) (ω := ω) (degree := degree)
    (factor := fun c => (masterNormalFactors_central_and_isUnit X.over I r hr hcodim g c).2.2.2.choose_spec.unit)
    (d0 := 2) (k := -k) hfac
  have hrestr := (masterBorelRestrictionHom_mem_degree (X := X) (I := I) (r := r) (hr := hr)
    (hcodim := hcodim) (g := g) (ω := ω) (degree := degree) v u hu).2.2
  have htrans := localizedBorelTranslate_mem_degree (ComplexPoint Blc[X.over, I]) (fun _ _ => rfl) k v _ hrestr
  have hmem := SetLike.mul_mem_graded hmult htrans
  rw [show (-((-k) * 2) + v) = v + (2 * k) by ring] at hmem
  exact masterBorelRestrictionEquiv_symm_mem_degree (X := X) (I := I) (r := r) (hr := hr)
    (hcodim := hcodim) (g := g) (ω := ω) (degree := degree) (v + (2 * k)) 0 0 _
    (localizedBorelLoopDegree (ComplexPoint X.over) ℂ _).zero_mem
    (localizedBorelLoopDegree (ComplexPoint Zc[X.over, I]) ℂ _).zero_mem hmem

/-- The coefficient of the shifted slice at an effective ordinary coordinate is the sum
of the three fixed-component maps applied to the input coefficients at the shifted
coordinates prescribed by the fixed-restriction formulas. -/
theorem masterBulkShift_coeff_components :
    letI := masterTargetMulAction g
    letI := masterTarget_continuousSMul g
    letI : MulAction ℂˣ (ComplexPoint X.over) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint X.over))
    letI : ContinuousSMul ℂˣ (ComplexPoint X.over) :=
      trivialTorusAction_continuousSMul (ComplexPoint X.over)
    letI : MulAction ℂˣ (ComplexPoint Zc[X.over, I]) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Zc[X.over, I]))
    letI : ContinuousSMul ℂˣ (ComplexPoint Zc[X.over, I]) :=
      trivialTorusAction_continuousSMul (ComplexPoint Zc[X.over, I])
    letI : MulAction ℂˣ (ComplexPoint Blc[X.over, I]) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Blc[X.over, I]))
    letI : ContinuousSMul ℂˣ (ComplexPoint Blc[X.over, I]) :=
      trivialTorusAction_continuousSMul (ComplexPoint Blc[X.over, I])
    ∀ (k : ℤ) (f : C[X, I, ω, degree]) (m : BulkMonomial[degree]) (q : D[X, I]),
      (iritaniGiventalShift X.over I r hr hcodim g (masterBlowup_left X.over I ▸ ω)
        ((masterCurveCoordinates X.over I r hr hcodim g).symm (MasterCurveCoordinate.mk 0 0 0 k))
        (masterRationalBulkSlice X I r hr hcodim g ω degree f m)).val.coeff
          ((masterEffectiveOrdinaryCoordinate X I r hr hcodim g) q +
            (⟨(0, ![min 0 k, 0, 0]), rfl⟩ : masterOrdinaryCoordinateSubgroup N₁[X.over])) =
        masterBulkShiftComponentX X I r hr hcodim g k
          ((intoAmbientLocalizedGiventalSpace X.over I r hr hcodim g
            (masterBlowup_left X.over I ▸ ω)
            (masterRationalBulkSlice X I r hr hcodim g ω degree f m)).coeff
            (((masterEffectiveOrdinaryCoordinate X I r hr hcodim g) q +
              (⟨(0, ![min 0 k, 0, 0]), rfl⟩ : masterOrdinaryCoordinateSubgroup N₁[X.over])) -
              (⟨(0, ![k, 0, 0]), rfl⟩ : masterOrdinaryCoordinateSubgroup N₁[X.over]))) +
        masterBulkShiftComponentZ X I r hr hcodim g k
          ((intoAmbientLocalizedGiventalSpace X.over I r hr hcodim g
            (masterBlowup_left X.over I ▸ ω)
            (masterRationalBulkSlice X I r hr hcodim g ω degree f m)).coeff
            (((masterEffectiveOrdinaryCoordinate X I r hr hcodim g) q +
              (⟨(0, ![min 0 k, 0, 0]), rfl⟩ : masterOrdinaryCoordinateSubgroup N₁[X.over])) -
              (⟨(0, ![0, k, 0]), rfl⟩ : masterOrdinaryCoordinateSubgroup N₁[X.over]))) +
        masterBulkShiftComponentXt X I r hr hcodim g k
          ((intoAmbientLocalizedGiventalSpace X.over I r hr hcodim g
            (masterBlowup_left X.over I ▸ ω)
            (masterRationalBulkSlice X I r hr hcodim g ω degree f m)).coeff
            ((masterEffectiveOrdinaryCoordinate X I r hr hcodim g) q +
              (⟨(0, ![min 0 k, 0, 0]), rfl⟩ : masterOrdinaryCoordinateSubgroup N₁[X.over]))) := by
  letI := masterTargetMulAction g
  letI := masterTarget_continuousSMul g
  letI : MulAction ℂˣ (ComplexPoint X.over) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint X.over))
  letI : ContinuousSMul ℂˣ (ComplexPoint X.over) :=
    trivialTorusAction_continuousSMul (ComplexPoint X.over)
  letI : MulAction ℂˣ (ComplexPoint Zc[X.over, I]) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Zc[X.over, I]))
  letI : ContinuousSMul ℂˣ (ComplexPoint Zc[X.over, I]) :=
    trivialTorusAction_continuousSMul (ComplexPoint Zc[X.over, I])
  letI : MulAction ℂˣ (ComplexPoint Blc[X.over, I]) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Blc[X.over, I]))
  letI : ContinuousSMul ℂˣ (ComplexPoint Blc[X.over, I]) :=
    trivialTorusAction_continuousSMul (ComplexPoint Blc[X.over, I])
  intro k f m q
  classical
  set slice := masterRationalBulkSlice X I r hr hcodim g ω degree f m with hslice
  set out := (iritaniGiventalShift X.over I r hr hcodim g (masterBlowup_left X.over I ▸ ω)
    ((masterCurveCoordinates X.over I r hr hcodim g).symm (MasterCurveCoordinate.mk 0 0 0 k))
    slice).val with hout
  set inp := intoAmbientLocalizedGiventalSpace X.over I r hr hcodim g
    (masterBlowup_left X.over I ▸ ω) slice with hinp
  set d0 : masterOrdinaryCoordinateSubgroup N₁[X.over] :=
    (masterEffectiveOrdinaryCoordinate X I r hr hcodim g) q +
      (⟨(0, ![min 0 k, 0, 0]), rfl⟩ : masterOrdinaryCoordinateSubgroup N₁[X.over]) with hd0
  set xk : masterOrdinaryCoordinateSubgroup N₁[X.over] :=
    (⟨(0, ![k, 0, 0]), rfl⟩ : masterOrdinaryCoordinateSubgroup N₁[X.over]) with hxk
  set yk : masterOrdinaryCoordinateSubgroup N₁[X.over] :=
    (⟨(0, ![0, k, 0]), rfl⟩ : masterOrdinaryCoordinateSubgroup N₁[X.over]) with hyk
  obtain ⟨fX, fZN, fZP, fXt, -, hfXeq, -, hfZNeq, -, hfZeq, -, hfXteq, hcomp⟩ :=
    masterPureCocharacterFixedRestrictions_spec_components X.over I r hr hcodim g
      (masterBlowup_left X.over I ▸ ω) k slice out
      (masterPureCocharacterFixedRestrictions X.over I r hr hcodim g
        (masterBlowup_left X.over I ▸ ω) k slice)
  have hcompd := hcomp d0
  rw [hfXeq, hfZNeq, hfZeq, hfXteq, ← hinp, ← hxk, ← hyk] at hcompd
  have hCX : ∀ u : L[X, I],
      masterBorelRestrictionHom X.over I g (masterBulkShiftComponentX X I r hr hcodim g k u) =
        (((iritaniChernMultiplier
          (R := Subring.center (LocalizedBorelLoopCohomology (ComplexPoint X.over) ℂ))
          (fun c => (masterNormalFactors_central_and_isUnit X.over I r hr hcodim g c).1.choose_spec.unit)
          k).1.1) *
        localizedBorelTranslate (ComplexPoint X.over) (fun _ _ => rfl) k
          ((masterBorelRestrictionHom X.over I g u).1), 0, 0) := by
    intro u
    rw [masterBulkShiftComponentX_apply (X := X) (I := I) (r := r) (hr := hr)
      (hcodim := hcodim) (g := g) (ω := ω) (degree := degree) k u, ← masterBorelRestrictionEquiv_apply X.over I r hr hcodim g,
      AlgEquiv.apply_symm_apply]
  have hCZ : ∀ u : L[X, I],
      masterBorelRestrictionHom X.over I g (masterBulkShiftComponentZ X I r hr hcodim g k u) =
        (0, (((iritaniChernMultiplier
          (R := Subring.center (LocalizedBorelLoopCohomology (ComplexPoint Zc[X.over, I]) ℂ))
          (fun c => (masterNormalFactors_central_and_isUnit X.over I r hr hcodim g c).2.1.choose_spec.unit)
          k).1.1) *
        ((iritaniChernMultiplier
          (R := Subring.center (LocalizedBorelLoopCohomology (ComplexPoint Zc[X.over, I]) ℂ))
          (fun c => (masterNormalFactors_central_and_isUnit X.over I r hr hcodim g c).2.2.1.choose_spec.unit)
          (-k)).1.1)) *
        localizedBorelTranslate (ComplexPoint Zc[X.over, I]) (fun _ _ => rfl) k
          ((masterBorelRestrictionHom X.over I g u).2.1), 0) := by
    intro u
    rw [masterBulkShiftComponentZ_apply (X := X) (I := I) (r := r) (hr := hr)
      (hcodim := hcodim) (g := g) (ω := ω) (degree := degree) k u, ← masterBorelRestrictionEquiv_apply X.over I r hr hcodim g,
      AlgEquiv.apply_symm_apply]
  have hCXt : ∀ u : L[X, I],
      masterBorelRestrictionHom X.over I g (masterBulkShiftComponentXt X I r hr hcodim g k u) =
        (0, 0, ((iritaniChernMultiplier
          (R := Subring.center (LocalizedBorelLoopCohomology (ComplexPoint Blc[X.over, I]) ℂ))
          (fun c => (masterNormalFactors_central_and_isUnit X.over I r hr hcodim g c).2.2.2.choose_spec.unit)
          (-k)).1.1) *
        localizedBorelTranslate (ComplexPoint Blc[X.over, I]) (fun _ _ => rfl) k
          ((masterBorelRestrictionHom X.over I g u).2.2)) := by
    intro u
    rw [masterBulkShiftComponentXt_apply (X := X) (I := I) (r := r) (hr := hr)
      (hcodim := hcodim) (g := g) (ω := ω) (degree := degree) k u, ← masterBorelRestrictionEquiv_apply X.over I r hr hcodim g,
      AlgEquiv.apply_symm_apply]
  have hequiv := masterBorelRestrictionHom_bijective X.over I r hr hcodim g
  apply hequiv.injective
  refine Eq.trans ?_ (((map_add (masterBorelRestrictionHom X.over I g) _ _).trans
    (congrArg (· + _) (map_add (masterBorelRestrictionHom X.over I g) _ _))).trans
    (congrArg₂ (· + ·) (congrArg₂ (· + ·) (hCX _) (hCZ _)) (hCXt _))).symm
  obtain ⟨h1, h2, h3⟩ := hcompd
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · rw [h1, Prod.fst_add, Prod.fst_add, add_zero, add_zero]
  · rw [h2]
    simp only [Prod.fst_add, Prod.snd_add, add_zero, zero_add]
  · rw [h3]
    simp only [Prod.fst_add, Prod.snd_add, add_zero, zero_add]

/-- The ample energy of an effective class expressed through its ordinary coordinate is
the ordinary energy of that coordinate; hence energies of shifted classes differ by the
ordinary energy of the shift. -/
theorem masterEffectiveOrdinaryCoordinate_energy_add (q q' : D[X, I])
    (t : masterOrdinaryCoordinateSubgroup N₁[X.over])
    (h : masterEffectiveOrdinaryCoordinate X I r hr hcodim g q' =
      masterEffectiveOrdinaryCoordinate X I r hr hcodim g q + t) :
    Energy[X, I, ω] q' = Energy[X, I, ω] q +
      masterOrdinaryEnergy X.over I r hr hcodim g
        (masterOrdinaryCurveCoord_surjective X.over I r hr hcodim _ g)
        (masterBlowup_left X.over I ▸ ω) t := by
  haveI : IsProper (masterBlowup X.over I).hom :=
    inferInstanceAs (IsProper (masterEquivariantTarget X I).structureMap)
  have hwt : ∀ q0 : D[X, I], Energy[X, I, ω] q0 =
      masterOrdinaryEnergy X.over I r hr hcodim g
        (masterOrdinaryCurveCoord_surjective X.over I r hr hcodim _ g)
        (masterBlowup_left X.over I ▸ ω)
        (masterEffectiveOrdinaryCoordinate X I r hr hcodim g q0) := by
    intro q0
    have h1 := masterEffectiveEquiv_energy X I r hr hcodim g ω
      (masterBlowup_left X.over I ▸ ω) rfl q0
    rw [masterEffectiveEnergy_eq_masterOrdinaryEnergy, masterEffectiveEquiv_toOrdinary] at h1
    exact h1.symm
  rw [hwt q', hwt q, h, map_add]

/-- The lattice degree of an ordinary step `(0, ![a, b, 0])` is `4a + 2rb`. -/
theorem masterLatticeDegree_step (a b : ℤ) :
    (equivariantCurveLattice ℂ X.over I r hr hcodim _ g).1.2.2.2 (0, ![a, b, 0]) =
      4 * a + 2 * (r : ℤ) * b := by
  haveI : IsProper (X.over.left ↘ Spec (.of ℂ)) := inferInstanceAs (IsProper X.over.hom)
  haveI : Smooth (X.over.left ↘ Spec (.of ℂ)) := inferInstanceAs (Smooth X.over.hom)
  haveI : SmoothOfRelativeDimension (TopologicalSpace.dim X.over.left)
      (X.over.left ↘ Spec (.of ℂ)) :=
    inferInstanceAs (SmoothOfRelativeDimension (TopologicalSpace.dim X.over.left) X.over.hom)
  have hlatdeg : (equivariantCurveLattice ℂ X.over I r hr hcodim _ g).1.2.2.2 =
      HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.coordinates_and_curve_monomials.grading_of_curve_monomials.gradingOfCurveMonomials
        (k := ℂ) (X := X.over.left) (TopologicalSpace.dim X.over.left) (r : ℤ) := by
    have grading_eq (m : ℕ) [SmoothOfRelativeDimension m (X.over.left ↘ Spec (.of ℂ))] :
        HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.coordinates_and_curve_monomials.grading_of_curve_monomials.gradingOfCurveMonomials
            (k := ℂ) (X := X.over.left) m (r : ℤ) =
          HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.coordinates_and_curve_monomials.grading_of_curve_monomials.gradingOfCurveMonomials
            (k := ℂ) (X := X.over.left) (TopologicalSpace.dim X.over.left) (r : ℤ) := by
      have hmn : m = TopologicalSpace.dim X.over.left :=
        (SmoothOfRelativeDimension.dim_eq (X.over.left ↘ Spec (.of ℂ)) m).symm.trans
          (SmoothOfRelativeDimension.dim_eq (X.over.left ↘ Spec (.of ℂ)) _)
      subst m
      rfl
    refine @grading_eq _ ?_
    apply smoothOfRelativeDimension_of_topologicalKrullDim_eq X.over.hom
    change topologicalKrullDim X.over.left = WithBot.some (WithTop.some _)
    have decode (a : WithBot ℕ∞) (ha : a ≠ ⊥) (hb : a.unbot ha ≠ ⊤) :
        a = WithBot.some (WithTop.some ((a.unbot ha).untop hb)) :=
      (WithBot.coe_unbot a ha).symm.trans (congrArg WithBot.some (WithTop.coe_untop _ hb).symm)
    generalize_proofs
    exact decode _ (by assumption) (by assumption)
  rw [hlatdeg]
  change 2 * degreeOnNumericalQuotient (X.over.left ↘ Spec (.of ℂ)) _ (0 : N₁[X.over]) +
      4 * ![a, b, 0] 0 + 2 * (r : ℤ) * ![a, b, 0] 1 + 2 * ![a, b, 0] 2 = _
  have hz : ∀ L : TauCeti.AlgebraicGeometry.InvertibleSheaf X.over.left,
      degreeOnNumericalQuotient (X.over.left ↘ Spec (.of ℂ)) L (0 : N₁[X.over]) = 0 :=
    fun L => map_zero _
  rw [hz]
  show 2 * (0 : ℤ) + 4 * a + 2 * (r : ℤ) * b + 2 * 0 = 4 * a + 2 * (r : ℤ) * b
  ring

/-- The normalized rational shift extends uniquely to the joint completion by
acting on each bulk slice, shifting Novikov and loop degrees as in the rational formula. -/
@[blueprint "master_rational_bulk_shift_exists_unique"]
theorem masterRationalBulkShift_existsUnique (k : ℤ) :
    letI := masterTargetMulAction g
    letI := masterTarget_continuousSMul g
    ∃! M : C[X, I, ω, degree] →ₗ[ℂ] C[X, I, ω, degree], MasterRationalBulkShiftSpec X I r hr hcodim g ω degree k M := by
  letI := masterTargetMulAction g
  letI := masterTarget_continuousSMul g
  -- Existence, in coefficient form: the output coefficient at `(q, m)` is the
  -- shifted slice coefficient prescribed by the specification.
  have hexists : ∃ M : C[X, I, ω, degree] →ₗ[ℂ] C[X, I, ω, degree],
      ∀ (f : C[X, I, ω, degree]) (q : D[X, I]) (m : BulkMonomial[degree]),
        coeff[X, I, ω, degree] q m (M f) =
          (iritaniGiventalShift X.over I r hr hcodim g (masterBlowup_left X.over I ▸ ω)
            ((masterCurveCoordinates X.over I r hr hcodim g).symm
              (MasterCurveCoordinate.mk 0 0 0 k))
            (masterRationalBulkSlice X I r hr hcodim g ω degree f m)).val.coeff
            ((masterEffectiveOrdinaryCoordinate X I r hr hcodim g) q +
              (⟨(0, ![min 0 k, 0, 0]), rfl⟩ : masterOrdinaryCoordinateSubgroup _)) := by
    classical
    set off : masterOrdinaryCoordinateSubgroup N₁[X.over] :=
      (⟨(0, ![min 0 k, 0, 0]), rfl⟩ : masterOrdinaryCoordinateSubgroup N₁[X.over]) with hoff
    set xk : masterOrdinaryCoordinateSubgroup N₁[X.over] :=
      (⟨(0, ![k, 0, 0]), rfl⟩ : masterOrdinaryCoordinateSubgroup N₁[X.over]) with hxk
    set yk : masterOrdinaryCoordinateSubgroup N₁[X.over] :=
      (⟨(0, ![0, k, 0]), rfl⟩ : masterOrdinaryCoordinateSubgroup N₁[X.over]) with hyk
    set qshift : Fin 3 → D[X, I] → Option D[X, I] := fun i q =>
      if h : ∃ q', masterEffectiveOrdinaryCoordinate X I r hr hcodim g q' =
          masterEffectiveOrdinaryCoordinate X I r hr hcodim g q +
            ![off - xk, off - yk, off] i then some h.choose else none with hqshift
    have hshift_spec : ∀ (i : Fin 3) (q q' : D[X, I]), qshift i q = some q' →
        masterEffectiveOrdinaryCoordinate X I r hr hcodim g q' =
          masterEffectiveOrdinaryCoordinate X I r hr hcodim g q +
            ![off - xk, off - yk, off] i := by
      intro i q q' h
      by_cases hex : ∃ q'', masterEffectiveOrdinaryCoordinate X I r hr hcodim g q'' =
          masterEffectiveOrdinaryCoordinate X I r hr hcodim g q +
            ![off - xk, off - yk, off] i
      · have hqs : qshift i q = some hex.choose := dif_pos hex
        rw [hqs] at h
        have hqq : hex.choose = q' := Option.some.inj h
        rw [← hqq]
        exact hex.choose_spec
      · have hqs : qshift i q = none := dif_neg hex
        rw [hqs] at h
        cases h
    have hL : ∀ (i : Fin 3) (v : ℤ) (u : L[X, I]), u ∈ Grading[X, I].piece v →
        ![masterBulkShiftComponentX X I r hr hcodim g k,
          masterBulkShiftComponentZ X I r hr hcodim g k,
          masterBulkShiftComponentXt X I r hr hcodim g k] i u ∈
          Grading[X, I].piece (v + ![(-2 * k), (2 * k - 2 * k * (r : ℤ)), (2 * k)] i) := by
      intro i v u hu
      fin_cases i
      · exact masterBulkShiftComponentX_mem_degree (X := X) (I := I) (r := r) (hr := hr)
          (hcodim := hcodim) (g := g) (ω := ω) (degree := degree) k v u hu
      · exact masterBulkShiftComponentZ_mem_degree (X := X) (I := I) (r := r) (hr := hr)
          (hcodim := hcodim) (g := g) (ω := ω) (degree := degree) k v u hu
      · exact masterBulkShiftComponentXt_mem_degree (X := X) (I := I) (r := r) (hr := hr)
          (hcodim := hcodim) (g := g) (ω := ω) (degree := degree) k v u hu
    have hdeg2 : ∀ (i : Fin 3) (q q' : D[X, I]), qshift i q = some q' →
        novikovCurveDegree (W[X, I]) q' = novikovCurveDegree (W[X, I]) q +
          ![(equivariantCurveLattice ℂ X.over I r hr hcodim _ g).1.2.2.2 (off - xk).val,
            (equivariantCurveLattice ℂ X.over I r hr hcodim _ g).1.2.2.2 (off - yk).val,
            (equivariantCurveLattice ℂ X.over I r hr hcodim _ g).1.2.2.2 off.val] i := by
      intro i q q' h
      have hcoord := hshift_spec i q q' h
      fin_cases i <;>
        exact masterEffectiveOrdinaryCoordinate_degree_add X I r hr hcodim g q q' _ hcoord
    have hwt2 : ∀ (i : Fin 3) (q q' : D[X, I]), qshift i q = some q' →
        Energy[X, I, ω] q' ≤ Energy[X, I, ω] q +
          ![masterOrdinaryEnergy X.over I r hr hcodim g
              (masterOrdinaryCurveCoord_surjective X.over I r hr hcodim _ g)
              (masterBlowup_left X.over I ▸ ω) (off - xk),
            masterOrdinaryEnergy X.over I r hr hcodim g
              (masterOrdinaryCurveCoord_surjective X.over I r hr hcodim _ g)
              (masterBlowup_left X.over I ▸ ω) (off - yk),
            masterOrdinaryEnergy X.over I r hr hcodim g
              (masterOrdinaryCurveCoord_surjective X.over I r hr hcodim _ g)
              (masterBlowup_left X.over I ▸ ω) off] i := by
      intro i q q' h
      have hcoord := hshift_spec i q q' h
      fin_cases i <;>
        exact le_of_eq (masterEffectiveOrdinaryCoordinate_energy_add (X := X) (I := I) (r := r)
          (hr := hr) (hcodim := hcodim) (g := g) (ω := ω) (degree := degree) q q' _ hcoord)
    have hinj2 : ∀ (i : Fin 3) (q q' q'' : D[X, I]), qshift i q = some q'' →
        qshift i q' = some q'' → q = q' := by
      intro i q q' q'' h1 h2
      have c1 := hshift_spec i q q'' h1
      have c2 := hshift_spec i q' q'' h2
      apply masterEffectiveOrdinaryCoordinate_injective X I r hr hcodim g
      have hcc : masterEffectiveOrdinaryCoordinate X I r hr hcodim g q +
            ![off - xk, off - yk, off] i =
          masterEffectiveOrdinaryCoordinate X I r hr hcodim g q' +
            ![off - xk, off - yk, off] i := c1.symm.trans c2
      exact add_right_cancel_iff.mp hcc
    obtain ⟨Φ, hΦ⟩ := gradedNovikovBulkCompletion_shift_exists ℂ Grading[X, I]
      (novikovCurveDegree (W[X, I])) Energy[X, I, ω] degree qshift
      ![masterBulkShiftComponentX X I r hr hcodim g k,
        masterBulkShiftComponentZ X I r hr hcodim g k,
        masterBulkShiftComponentXt X I r hr hcodim g k]
      ![(-2 * k), (2 * k - 2 * k * (r : ℤ)), (2 * k)]
      ![(equivariantCurveLattice ℂ X.over I r hr hcodim _ g).1.2.2.2 (off - xk).val,
        (equivariantCurveLattice ℂ X.over I r hr hcodim _ g).1.2.2.2 (off - yk).val,
        (equivariantCurveLattice ℂ X.over I r hr hcodim _ g).1.2.2.2 off.val]
      ![masterOrdinaryEnergy X.over I r hr hcodim g
          (masterOrdinaryCurveCoord_surjective X.over I r hr hcodim _ g)
          (masterBlowup_left X.over I ▸ ω) (off - xk),
        masterOrdinaryEnergy X.over I r hr hcodim g
          (masterOrdinaryCurveCoord_surjective X.over I r hr hcodim _ g)
          (masterBlowup_left X.over I ▸ ω) (off - yk),
        masterOrdinaryEnergy X.over I r hr hcodim g
          (masterOrdinaryCurveCoord_surjective X.over I r hr hcodim _ g)
          (masterBlowup_left X.over I ▸ ω) off] hL hdeg2 hwt2 hinj2
    refine ⟨Φ, fun f q m => ?_⟩
    rw [hΦ f q m, masterBulkShift_coeff_components (X := X) (I := I) (r := r) (hr := hr)
      (hcodim := hcodim) (g := g) (ω := ω) (degree := degree) k f m q,
      Fin.sum_univ_three, add_sub_assoc, add_sub_assoc, ← hoff, ← hxk, ← hyk]
    congr 1
    · congr 1
      · by_cases hex : ∃ q', masterEffectiveOrdinaryCoordinate X I r hr hcodim g q' =
            masterEffectiveOrdinaryCoordinate X I r hr hcodim g q + (off - xk)
        · have hqs : qshift 0 q = some hex.choose := dif_pos hex
          rw [hqs]
          show masterBulkShiftComponentX X I r hr hcodim g k
              (coeff[X, I, ω, degree] hex.choose m f) = _
          congr 1
          rw [ambientMasterRationalBulkSlice_coeff, dif_pos hex]
        · have hqs : qshift 0 q = none := dif_neg hex
          rw [hqs]
          show (0 : L[X, I]) = masterBulkShiftComponentX X I r hr hcodim g k _
          rw [ambientMasterRationalBulkSlice_coeff, dif_neg hex, map_zero]
      · by_cases hex : ∃ q', masterEffectiveOrdinaryCoordinate X I r hr hcodim g q' =
            masterEffectiveOrdinaryCoordinate X I r hr hcodim g q + (off - yk)
        · have hqs : qshift 1 q = some hex.choose := dif_pos hex
          rw [hqs]
          show masterBulkShiftComponentZ X I r hr hcodim g k
              (coeff[X, I, ω, degree] hex.choose m f) = _
          congr 1
          rw [ambientMasterRationalBulkSlice_coeff, dif_pos hex]
        · have hqs : qshift 1 q = none := dif_neg hex
          rw [hqs]
          show (0 : L[X, I]) = masterBulkShiftComponentZ X I r hr hcodim g k _
          rw [ambientMasterRationalBulkSlice_coeff, dif_neg hex, map_zero]
    · by_cases hex : ∃ q', masterEffectiveOrdinaryCoordinate X I r hr hcodim g q' =
          masterEffectiveOrdinaryCoordinate X I r hr hcodim g q + off
      · have hqs : qshift 2 q = some hex.choose := dif_pos hex
        rw [hqs]
        show masterBulkShiftComponentXt X I r hr hcodim g k
            (coeff[X, I, ω, degree] hex.choose m f) = _
        congr 1
        rw [ambientMasterRationalBulkSlice_coeff, dif_pos hex]
      · have hqs : qshift 2 q = none := dif_neg hex
        rw [hqs]
        show (0 : L[X, I]) = masterBulkShiftComponentXt X I r hr hcodim g k _
        rw [ambientMasterRationalBulkSlice_coeff, dif_neg hex, map_zero]
  obtain ⟨M₀, hM₀⟩ := hexists
  have hM₀spec : MasterRationalBulkShiftSpec X I r hr hcodim g ω degree k M₀ := by
    intro f q m
    exact hM₀ f q m
  refine ⟨M₀, hM₀spec, fun M' hM' => ?_⟩
  apply LinearMap.ext
  intro f
  apply gradedNovikovBulkCoeff_ext ℂ L[X, I] Grading[X, I] D[X, I]
    (novikovCurveDegree (W[X, I])) Energy[X, I, ω] degree
  intro q m
  rw [hM' f q m, hM₀spec f q m]

/-- The pure cocharacter shift of order `k` acting bulk coefficient by bulk
coefficient after removal of `x^(min 0 k)`. At `k = 1` it is the rational shift;
at `k = -1` it is `x` times the inverse rational shift. -/
@[blueprint "master_rational_bulk_shift"]
def masterRationalBulkShift (k : ℤ) :
    letI := masterTargetMulAction g
    letI := masterTarget_continuousSMul g
    C[X, I, ω, degree] →ₗ[ℂ] C[X, I, ω, degree] :=
  (masterRationalBulkShift_existsUnique (X := X) (I := I) (r := r) (hr := hr)
    (hcodim := hcodim) (g := g) (ω := ω) (degree := degree) k).exists.choose

/-- The bulk shift agrees coefficientwise with the normalized actual rational shift. -/
@[blueprint "master_rational_bulk_shift_coefficients"]
theorem masterRationalBulkShift_coefficients (k : ℤ) :
    MasterRationalBulkShiftSpec X I r hr hcodim g ω degree k
      (masterRationalBulkShift X I r hr hcodim g ω degree k) :=
  (masterRationalBulkShift_existsUnique (X := X) (I := I) (r := r) (hr := hr)
    (hcodim := hcodim) (g := g) (ω := ω) (degree := degree) k).exists.choose_spec

variable (bulk : Index → @BorelCohomologyRing F[X, I] inferInstance (masterTargetMulAction g)
    (masterTarget_continuousSMul g) ℂ inferInstance)
  (hbulk : ∀ a q, q ≠ degree a → (bulk a) q = 0)

/-- The pure cocharacter shift conjugated by the actual descendant fundamental
solution, with the same normalization for negative powers. For the positive
generator this is `M_W(θ)⁻¹ 𝒮 M_W(θ)` and for the inverse generator it is
`M_W(θ)⁻¹ (x · 𝒮⁻¹) M_W(θ)`. -/
@[blueprint "master_conjugated_rational_bulk_shift"]
def masterConjugatedRationalBulkShift (k : ℤ) :
    letI := masterTargetMulAction g
    letI := masterTarget_continuousSMul g
    C[X, I, ω, degree] →ₗ[ℂ] C[X, I, ω, degree] :=
  letI := masterTargetModObj g
  letI := masterTargetMulAction g
  letI := masterTarget_continuousSMul g
  let action := masterTarget_action_coordinates g
  let M : C[X, I, ω, degree] ≃ₗ[ℂ] C[X, I, ω, degree] := @equivariantFundamentalSolutionEquiv W[X, I]
    (masterTargetModObj g) (masterTargetMulAction g) (masterTarget_continuousSMul g)
    action ω degree (fun a => bulk a) hbulk
  M.symm.toLinearMap.comp ((masterRationalBulkShift X I r hr hcodim g ω degree k).comp M.toLinearMap)


end HodgeAtoms

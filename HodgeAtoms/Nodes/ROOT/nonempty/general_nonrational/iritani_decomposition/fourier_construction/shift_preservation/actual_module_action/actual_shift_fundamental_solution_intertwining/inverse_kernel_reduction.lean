module

public import HodgeAtoms.Nodes.«def».iritani.seidel_space.correspondence.bulk_split

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.kernel_reduction
public import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.generation.shift_system
public import HodgeAtoms.Nodes.«def».iritani.equivariant_fundamental_solution_operator
public import HodgeAtoms.Nodes.«def».iritani.seidel_section_factor.normal_factor_units
public import HodgeAtoms.Nodes.«def».iritani.master_section_and_maximal_component
public import HodgeAtoms.Nodes.«def».iritani.master_curve_coordinates.api
public import HodgeAtoms.Nodes.«def».iritani.borel_trivial_action_localized_equiv_public.trivialActionLocalizedHom
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.structure_constants.bulk_coefficient_bookkeeping.coefficient_finiteness_public.bulkKoszulSign
public import Mathlib.Data.Multiset.Sort

import HodgeAtoms.Nodes.«def».iritani.master_rational_bulk_shift.component_apply.api
import HodgeAtoms.Nodes.«def».iritani.master_localized_seidel_shift.kernel_spec.api
import HodgeAtoms.Nodes.«def».iritani_actual_inverse_seidel_shift.masterInfinityLineClass.api
import HodgeAtoms.Nodes.«def».iritani.master_effective_ordinary_coordinate.api
import HodgeAtoms.Nodes.«def».iritani.master_section_and_maximal_component.masterSectionClass.api
import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.generation.shift_components
import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.leading.exceptional_leading.effective_coordinates
import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.leading.antidiagonal_zero
import HodgeAtoms.Nodes.«def».iritani.master_normal_chern_factors_public.translate
import HodgeAtoms.Nodes.«def».iritani.borel_trivial_action_localized_equiv_public.trivialActionLocalizedHom.api
import HodgeAtoms.Nodes.«def».iritani.rational_bulk_lattice_inclusion.api
import HodgeAtoms.Nodes.«def».iritani.seidel_space.correspondence.api
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.koszul
import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.sign.koszul_count
import HodgeAtoms.Nodes.«def».iritani.graded_novikov_bulk.action.coefficient.basic.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.child4_public.gradedNovikovBulkCompletion.api

public noncomputable section

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory
open TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring
open scoped MonObj BigOperators TensorProduct

namespace HodgeAtoms

set_option quotPrecheck false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "Index" => {a : ℕ // 0 < a}

local notation "EvenIdx[" d "]" => {a : {n : ℕ // 0 < n} // Even (d a)}
local notation "OddIdx[" d "]" => {a : {n : ℕ // 0 < n} // Odd (d a)}
local notation "BulkIndex[" d "]" => ((EvenIdx[d] →₀ ℕ) × Finset OddIdx[d])

/-! ### Part (a): Kernel-level reduction of the inverse shift intertwining -/

/-- Translating the kernel in a signed bulk convolution translates the convolution by the same
curve exponent. -/
theorem bulkKernelConvolution_translate_kernel
    {H : Type} [AddCommGroup H] [Module ℂ H]
    {M : Type} [AddCommMonoid M] [Finset.HasAntidiagonal M]
    (d : {a : ℕ // 0 < a} → ℕ)
    (hcan : ∀ x y z : M, x + z = y + z → x = y)
    (a : M) (K : M → BulkIndex[d] → (H →ₗ[ℂ] H))
    (f : M → BulkIndex[d] → H) (q : M) (mb : BulkIndex[d]) :
    bulkKernelConvolution d (curveTranslate a K) f q mb =
      curveTranslate a (bulkKernelConvolution d K f) q mb := by
  classical
  by_cases h : ∃ q', q' + a = q
  · obtain ⟨q', rfl⟩ := h
    rw [curveTranslate_add hcan, bulkKernelConvolution_def, bulkKernelConvolution_def]
    refine (Finset.sum_of_injOn (fun e : M × M => (e.1 + a, e.2))
      (fun e _ e' _ hee => ?_) (fun e he => ?_) (fun e he hne => ?_) (fun e _ => ?_)).symm
    · have h1 := congrArg Prod.fst hee
      have h2 := congrArg Prod.snd hee
      exact Prod.ext (hcan _ _ _ h1) h2
    · have he' : e.1 + e.2 = q' := Finset.mem_antidiagonal.mp (Finset.mem_coe.mp he)
      refine Finset.mem_coe.mpr (Finset.mem_antidiagonal.mpr ?_)
      show (e.1 + a) + e.2 = q' + a
      rw [add_right_comm, he']
    · refine Finset.sum_eq_zero fun p _ => Finset.sum_eq_zero fun t _ => ?_
      have hne1 : ¬ ∃ e₁, e₁ + a = e.1 := by
        rintro ⟨e₁, he₁⟩
        refine hne ⟨(e₁, e.2), Finset.mem_coe.mpr (Finset.mem_antidiagonal.mpr ?_),
          Prod.ext he₁ rfl⟩
        have he' := Finset.mem_antidiagonal.mp he
        rw [← he₁, add_right_comm] at he'
        exact hcan _ _ _ he'
      rw [curveTranslate_eq_zero a K e.1 (p.1, t) hne1, LinearMap.zero_apply, smul_zero]
    · refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun t _ => ?_
      show _ = oddMonomialSign d (mb.2 \ t) t •
        curveTranslate a K (e.1 + a) (p.1, t) (f e.2 (p.2, mb.2 \ t))
      rw [curveTranslate_add hcan]
  · rw [curveTranslate_eq_zero a _ q mb h, bulkKernelConvolution_def]
    refine Finset.sum_eq_zero fun e he => Finset.sum_eq_zero fun p _ =>
      Finset.sum_eq_zero fun t _ => ?_
    have hne1 : ¬ ∃ e₁, e₁ + a = e.1 := by
      rintro ⟨e₁, he₁⟩
      exact h ⟨e₁ + e.2, by rw [add_right_comm, he₁, Finset.mem_antidiagonal.mp he]⟩
    rw [curveTranslate_eq_zero a K e.1 (p.1, t) hne1, LinearMap.zero_apply, smul_zero]

/-- Signed bulk convolution is additive in the kernel. -/
theorem bulkKernelConvolution_add_kernel
    {H : Type} [AddCommGroup H] [Module ℂ H]
    {M : Type} [AddCommMonoid M] [Finset.HasAntidiagonal M]
    (d : {a : ℕ // 0 < a} → ℕ)
    (K₁ K₂ : M → BulkIndex[d] → (H →ₗ[ℂ] H))
    (f : M → BulkIndex[d] → H) (q : M) (mb : BulkIndex[d]) :
    bulkKernelConvolution d (fun q' m' => K₁ q' m' + K₂ q' m') f q mb =
      bulkKernelConvolution d K₁ f q mb + bulkKernelConvolution d K₂ f q mb := by
  simp only [bulkKernelConvolution_def, LinearMap.add_apply, smul_add, Finset.sum_add_distrib]

/-- On a space with trivial torus action, `localizedBorelTranslate` is semilinear with respect to
the homogeneous parameter translation automorphism. -/
theorem localizedBorelTranslate_smul (F : Type) [TopologicalSpace F] [MulAction ℂˣ F]
    [ContinuousSMul ℂˣ F] (htriv : ∀ (t : ℂˣ) (x : F), t • x = x)
    (k : ℤ) (s : HomogeneousParameterLocalization ℂ) (x : LocalizedBorelLoopCohomology F ℂ) :
    localizedBorelTranslate F htriv k (s • x) =
      homogeneousParameterTranslationAlgEquiv ℂ k s • localizedBorelTranslate F htriv k x := by
  obtain ⟨y, rfl⟩ := (trivialActionLocalizedEquiv F htriv).surjective x
  induction y using TensorProduct.inductionOn with
  | tmul a b =>
    rw [← map_smul (trivialActionLocalizedEquiv F htriv), TensorProduct.smul_tmul', smul_eq_mul,
      (trivialActionLocalizedHom_spec F htriv).2.2.1 k (s * a) b,
      (trivialActionLocalizedHom_spec F htriv).2.2.1 k a b,
      map_mul, ← smul_eq_mul, ← TensorProduct.smul_tmul',
      map_smul (trivialActionLocalizedEquiv F htriv)]
  | add u v hu hv =>
    rw [map_add, smul_add, map_add, map_add, smul_add, hu, hv]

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

local notation "L[" X ", " I "]" => LocalizedBorelLoopCohomology F[X, I] ℂ
local notation "loop[" X ", " I "]" => BorelLoopCohomologyRing F[X, I] ℂ
local notation "Grading[" X ", " I "]" =>
  (⟨localizedBorelLoopDegree F[X, I] ℂ, localizedBorelLoopDegree_isInternal F[X, I] ℂ⟩ :
    TauCeti.InternalGrading ℂ L[X, I] ℤ)
local notation "Energy[" X ", " I ", " ω "]" =>
  (ampleCurveEnergy (W[X, I]).structureMap ω).comp (D[X, I]).subtype
local notation "C[" X ", " I ", " ω ", " degree "]" =>
  gradedNovikovBulkCompletion ℂ L[X, I] Grading[X, I] D[X, I] (novikovCurveDegree W[X, I])
    Energy[X, I, ω] degree
local notation "BulkMonomial[" degree "]" =>
  (({a : Index // Even (degree a)} →₀ ℕ) × Finset {a : Index // Odd (degree a)})
local notation "coeff[" X ", " I ", " ω ", " degree "]" =>
  gradedNovikovBulkCoeff ℂ L[X, I] Grading[X, I] D[X, I] (novikovCurveDegree W[X, I])
    Energy[X, I, ω] degree

/-- For `k = -1`, `masterRationalShiftComp` equals the sum of the three fixed-component shift maps
applied to the curve-translated coefficient family. -/
theorem masterRationalShiftComp_neg_one_eq_translate
    (degree : Index → ℕ) (a b_fib : D[X, I])
    (ha : masterEffectiveOrdinaryCoordinate X I r hr hcodim g a =
      (⟨(0, ![1, 0, 0]), rfl⟩ : masterOrdinaryCoordinateSubgroup N₁[X.over]) -
        (⟨(0, ![0, 1, 0]), rfl⟩ : masterOrdinaryCoordinateSubgroup N₁[X.over]))
    (hb : masterEffectiveOrdinaryCoordinate X I r hr hcodim g b_fib =
      (⟨(0, ![0, 1, 0]), rfl⟩ : masterOrdinaryCoordinateSubgroup N₁[X.over])) :
    letI := masterTargetMulAction g
    letI := masterTarget_continuousSMul g
    ∀ (v : D[X, I] → BulkMonomial[degree] → L[X, I])
      (q : D[X, I]) (m : BulkMonomial[degree]),
      masterRationalShiftComp X I r hr hcodim g degree (-1) v q m =
        masterBulkShiftComponentX X I r hr hcodim g (-1) (v q m) +
          masterBulkShiftComponentZ X I r hr hcodim g (-1) (curveTranslate a v q m) +
          masterBulkShiftComponentXt X I r hr hcodim g (-1)
            (curveTranslate (b_fib + a) v q m) := by
  classical
  let := masterTargetMulAction g
  let := masterTarget_continuousSMul g
  intro v q m
  have hAtSelf : ∀ q0 : D[X, I],
      masterRationalShiftAt X I r hr hcodim g degree v
        (masterEffectiveOrdinaryCoordinate X I r hr hcodim g q0) m = v q0 m := by
    intro q0
    rw [masterRationalShiftAt_apply]
    have hex : ∃ q' : D[X, I], masterEffectiveOrdinaryCoordinate X I r hr hcodim g q' =
        masterEffectiveOrdinaryCoordinate X I r hr hcodim g q0 := ⟨q0, rfl⟩
    exact (dite_eq_left hex).trans (congrArg (fun z => v z m)
      (masterEffectiveOrdinaryCoordinate_injective X I r hr hcodim g hex.choose_spec))
  have hAtSub : ∀ e : D[X, I],
      masterRationalShiftAt X I r hr hcodim g degree v
        (masterEffectiveOrdinaryCoordinate X I r hr hcodim g q -
          masterEffectiveOrdinaryCoordinate X I r hr hcodim g e) m =
        curveTranslate e v q m := by
    intro e
    by_cases h : ∃ q', q' + e = q
    · obtain ⟨q', rfl⟩ := h
      rw [curveTranslate_add (fun x y z h => add_right_cancel h),
        masterEffectiveOrdinaryCoordinate_add, add_sub_cancel_right, hAtSelf]
    · rw [curveTranslate_eq_zero e v q m h, masterRationalShiftAt_apply]
      exact dite_eq_right fun ⟨q', hq'⟩ => h ⟨q',
        masterEffectiveOrdinaryCoordinate_injective X I r hr hcodim g
          (by rw [masterEffectiveOrdinaryCoordinate_add, hq', sub_add_cancel])⟩
  have hx : (⟨(0, ![1, 0, 0]), rfl⟩ : masterOrdinaryCoordinateSubgroup N₁[X.over]) =
      masterEffectiveOrdinaryCoordinate X I r hr hcodim g (b_fib + a) := by
    rw [masterEffectiveOrdinaryCoordinate_add, ha, hb]
    exact (add_sub_cancel _ _).symm
  have h0 : masterEffectiveOrdinaryCoordinate X I r hr hcodim g q +
      (⟨(0, ![min 0 (-1), 0, 0]), rfl⟩ : masterOrdinaryCoordinateSubgroup N₁[X.over]) =
      masterEffectiveOrdinaryCoordinate X I r hr hcodim g q -
        masterEffectiveOrdinaryCoordinate X I r hr hcodim g (b_fib + a) := by
    rw [← hx]
    refine (congrArg (_ + ·) (Subtype.ext (Prod.ext (neg_zero).symm (funext fun i => ?_)))).trans
      (sub_eq_add_neg _ _).symm
    fin_cases i <;> rfl
  have h1 : (⟨(0, ![-1, 0, 0]), rfl⟩ : masterOrdinaryCoordinateSubgroup N₁[X.over]) =
      -masterEffectiveOrdinaryCoordinate X I r hr hcodim g (b_fib + a) := by
    rw [← hx]
    refine Subtype.ext (Prod.ext (neg_zero).symm (funext fun i => ?_))
    fin_cases i <;> rfl
  have h2 : (⟨(0, ![0, -1, 0]), rfl⟩ : masterOrdinaryCoordinateSubgroup N₁[X.over]) =
      -masterEffectiveOrdinaryCoordinate X I r hr hcodim g b_fib := by
    rw [hb]
    refine Subtype.ext (Prod.ext (neg_zero).symm (funext fun i => ?_))
    fin_cases i <;> rfl
  have h3 : masterEffectiveOrdinaryCoordinate X I r hr hcodim g q -
      masterEffectiveOrdinaryCoordinate X I r hr hcodim g (b_fib + a) -
        -masterEffectiveOrdinaryCoordinate X I r hr hcodim g (b_fib + a) =
      masterEffectiveOrdinaryCoordinate X I r hr hcodim g q :=
    (sub_neg_eq_add _ _).trans (sub_add_cancel _ _)
  have h4 : masterEffectiveOrdinaryCoordinate X I r hr hcodim g q -
      masterEffectiveOrdinaryCoordinate X I r hr hcodim g (b_fib + a) -
        -masterEffectiveOrdinaryCoordinate X I r hr hcodim g b_fib =
      masterEffectiveOrdinaryCoordinate X I r hr hcodim g q -
        masterEffectiveOrdinaryCoordinate X I r hr hcodim g a := by
    rw [masterEffectiveOrdinaryCoordinate_add, sub_neg_eq_add, ← sub_sub,
      sub_right_comm, sub_add_cancel]
  rw [masterRationalShiftComp_apply]
  dsimp only
  rw [h0, h1, h2, h3, h4, hAtSelf, hAtSub, hAtSub]

/-- The `X`-component shift map is semilinear with respect to the homogeneous parameter
translation automorphism. -/
theorem masterBulkShiftComponentX_semilinear (k : ℤ) :
    letI := masterTargetMulAction g
    letI := masterTarget_continuousSMul g
    ∀ (s : HomogeneousParameterLocalization ℂ) (u : L[X, I]),
      masterBulkShiftComponentX X I r hr hcodim g k (s • u) =
        homogeneousParameterTranslationAlgEquiv ℂ k s •
          masterBulkShiftComponentX X I r hr hcodim g k u := by
  let := masterTargetMulAction g
  let := masterTarget_continuousSMul g
  let : MulAction ℂˣ (ComplexPoint X.over) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint X.over))
  let : ContinuousSMul ℂˣ (ComplexPoint X.over) :=
    trivialTorusAction_continuousSMul (ComplexPoint X.over)
  let : MulAction ℂˣ (ComplexPoint Zc[X.over, I]) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Zc[X.over, I]))
  let : ContinuousSMul ℂˣ (ComplexPoint Zc[X.over, I]) :=
    trivialTorusAction_continuousSMul (ComplexPoint Zc[X.over, I])
  let : MulAction ℂˣ (ComplexPoint Blc[X.over, I]) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Blc[X.over, I]))
  let : ContinuousSMul ℂˣ (ComplexPoint Blc[X.over, I]) :=
    trivialTorusAction_continuousSMul (ComplexPoint Blc[X.over, I])
  intro s u
  have hstep {A B C D : Type} [CommRing A] [Ring B] [Algebra A B] [AddCommMonoid C] [Module A C]
      [AddCommMonoid D] [Module A D] (τ : A →+* A) (f : B → B)
      (hf : ∀ (a : A) (b : B), f (a • b) = τ a • f b)
      (c : B) (a : A) {p q : B × C × D} (hpq : p = a • q) :
      (c * f p.1, (0 : C), (0 : D)) = τ a • (c * f q.1, (0 : C), (0 : D)) := by
    subst hpq
    rw [Prod.smul_fst, hf, mul_smul_comm]
    simp only [Prod.smul_mk, smul_zero]
  have hcomp := hstep
    (τ := (homogeneousParameterTranslationAlgEquiv ℂ k).toRingHom)
    (f := localizedBorelTranslate (ComplexPoint X.over) (fun _ _ => rfl) k)
    (hf := localizedBorelTranslate_smul (ComplexPoint X.over) (fun _ _ => rfl) k)
    (c := (iritaniChernMultiplier
      (R := Subring.center (LocalizedBorelLoopCohomology (ComplexPoint X.over) ℂ))
      (fun c => (masterNormalFactors_central_and_isUnit X.over I r hr hcodim g c).1.choose_spec.unit)
      k).1.1)
    (a := s)
    (map_smul (masterBorelRestrictionHom X.over I g) s u)
  exact (masterBulkShiftComponentX_eval X I r hr hcodim g k (s • u)).trans
    ((congrArg (masterBorelRestrictionEquiv X.over I r hr hcodim g).symm hcomp).trans
      ((map_smul (masterBorelRestrictionEquiv X.over I r hr hcodim g).symm _ _).trans
        (congrArg (homogeneousParameterTranslationAlgEquiv ℂ k s • ·)
          (masterBulkShiftComponentX_eval X I r hr hcodim g k u).symm)))

/-- The `Z`-component shift map is semilinear with respect to the homogeneous parameter
translation automorphism. -/
theorem masterBulkShiftComponentZ_semilinear (k : ℤ) :
    letI := masterTargetMulAction g
    letI := masterTarget_continuousSMul g
    ∀ (s : HomogeneousParameterLocalization ℂ) (u : L[X, I]),
      masterBulkShiftComponentZ X I r hr hcodim g k (s • u) =
        homogeneousParameterTranslationAlgEquiv ℂ k s •
          masterBulkShiftComponentZ X I r hr hcodim g k u := by
  let := masterTargetMulAction g
  let := masterTarget_continuousSMul g
  let : MulAction ℂˣ (ComplexPoint X.over) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint X.over))
  let : ContinuousSMul ℂˣ (ComplexPoint X.over) :=
    trivialTorusAction_continuousSMul (ComplexPoint X.over)
  let : MulAction ℂˣ (ComplexPoint Zc[X.over, I]) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Zc[X.over, I]))
  let : ContinuousSMul ℂˣ (ComplexPoint Zc[X.over, I]) :=
    trivialTorusAction_continuousSMul (ComplexPoint Zc[X.over, I])
  let : MulAction ℂˣ (ComplexPoint Blc[X.over, I]) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Blc[X.over, I]))
  let : ContinuousSMul ℂˣ (ComplexPoint Blc[X.over, I]) :=
    trivialTorusAction_continuousSMul (ComplexPoint Blc[X.over, I])
  intro s u
  have hstep {A B C D : Type} [CommRing A] [AddCommMonoid B] [Module A B] [Ring C] [Algebra A C]
      [AddCommMonoid D] [Module A D] (τ : A →+* A) (f : C → C)
      (hf : ∀ (a : A) (b : C), f (a • b) = τ a • f b)
      (c : C) (a : A) {p q : B × C × D} (hpq : p = a • q) :
      ((0 : B), c * f p.2.1, (0 : D)) = τ a • ((0 : B), c * f q.2.1, (0 : D)) := by
    subst hpq
    rw [Prod.smul_snd, Prod.smul_fst, hf, mul_smul_comm]
    simp only [Prod.smul_mk, smul_zero]
  have hcomp := hstep
    (τ := (homogeneousParameterTranslationAlgEquiv ℂ k).toRingHom)
    (f := localizedBorelTranslate (ComplexPoint Zc[X.over, I]) (fun _ _ => rfl) k)
    (hf := localizedBorelTranslate_smul (ComplexPoint Zc[X.over, I]) (fun _ _ => rfl) k)
    (c := ((iritaniChernMultiplier
        (R := Subring.center (LocalizedBorelLoopCohomology (ComplexPoint Zc[X.over, I]) ℂ))
        (fun c => (masterNormalFactors_central_and_isUnit X.over I r hr hcodim g c).2.1.choose_spec.unit)
        k).1.1) *
      ((iritaniChernMultiplier
        (R := Subring.center (LocalizedBorelLoopCohomology (ComplexPoint Zc[X.over, I]) ℂ))
        (fun c => (masterNormalFactors_central_and_isUnit X.over I r hr hcodim g c).2.2.1.choose_spec.unit)
        (-k)).1.1))
    (a := s)
    (map_smul (masterBorelRestrictionHom X.over I g) s u)
  exact (masterBulkShiftComponentZ_eval X I r hr hcodim g k (s • u)).trans
    ((congrArg (masterBorelRestrictionEquiv X.over I r hr hcodim g).symm hcomp).trans
      ((map_smul (masterBorelRestrictionEquiv X.over I r hr hcodim g).symm _ _).trans
        (congrArg (homogeneousParameterTranslationAlgEquiv ℂ k s • ·)
          (masterBulkShiftComponentZ_eval X I r hr hcodim g k u).symm)))

/-- The strict-transform component shift map is semilinear with respect to the homogeneous
parameter translation automorphism. -/
theorem masterBulkShiftComponentXt_semilinear (k : ℤ) :
    letI := masterTargetMulAction g
    letI := masterTarget_continuousSMul g
    ∀ (s : HomogeneousParameterLocalization ℂ) (u : L[X, I]),
      masterBulkShiftComponentXt X I r hr hcodim g k (s • u) =
        homogeneousParameterTranslationAlgEquiv ℂ k s •
          masterBulkShiftComponentXt X I r hr hcodim g k u := by
  let := masterTargetMulAction g
  let := masterTarget_continuousSMul g
  let : MulAction ℂˣ (ComplexPoint X.over) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint X.over))
  let : ContinuousSMul ℂˣ (ComplexPoint X.over) :=
    trivialTorusAction_continuousSMul (ComplexPoint X.over)
  let : MulAction ℂˣ (ComplexPoint Zc[X.over, I]) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Zc[X.over, I]))
  let : ContinuousSMul ℂˣ (ComplexPoint Zc[X.over, I]) :=
    trivialTorusAction_continuousSMul (ComplexPoint Zc[X.over, I])
  let : MulAction ℂˣ (ComplexPoint Blc[X.over, I]) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Blc[X.over, I]))
  let : ContinuousSMul ℂˣ (ComplexPoint Blc[X.over, I]) :=
    trivialTorusAction_continuousSMul (ComplexPoint Blc[X.over, I])
  intro s u
  have hstep {A B C D : Type} [CommRing A] [AddCommMonoid B] [Module A B] [AddCommMonoid C]
      [Module A C] [Ring D] [Algebra A D] (τ : A →+* A) (f : D → D)
      (hf : ∀ (a : A) (b : D), f (a • b) = τ a • f b)
      (c : D) (a : A) {p q : B × C × D} (hpq : p = a • q) :
      ((0 : B), (0 : C), c * f p.2.2) = τ a • ((0 : B), (0 : C), c * f q.2.2) := by
    subst hpq
    rw [Prod.smul_snd, Prod.smul_snd, hf, mul_smul_comm]
    simp only [Prod.smul_mk, smul_zero]
  have hcomp := hstep
    (τ := (homogeneousParameterTranslationAlgEquiv ℂ k).toRingHom)
    (f := localizedBorelTranslate (ComplexPoint Blc[X.over, I]) (fun _ _ => rfl) k)
    (hf := localizedBorelTranslate_smul (ComplexPoint Blc[X.over, I]) (fun _ _ => rfl) k)
    (c := (iritaniChernMultiplier
      (R := Subring.center (LocalizedBorelLoopCohomology (ComplexPoint Blc[X.over, I]) ℂ))
      (fun c => (masterNormalFactors_central_and_isUnit X.over I r hr hcodim g c).2.2.2.choose_spec.unit)
      (-k)).1.1)
    (a := s)
    (map_smul (masterBorelRestrictionHom X.over I g) s u)
  exact (masterBulkShiftComponentXt_eval X I r hr hcodim g k (s • u)).trans
    ((congrArg (masterBorelRestrictionEquiv X.over I r hr hcodim g).symm hcomp).trans
      ((map_smul (masterBorelRestrictionEquiv X.over I r hr hcodim g).symm _ _).trans
        (congrArg (homogeneousParameterTranslationAlgEquiv ℂ k s • ·)
          (masterBulkShiftComponentXt_eval X I r hr hcodim g k u).symm)))

/-- Reduction of the normalized inverse shift intertwining `M_W(θ) ∘ B₋(θ) = (x · 𝒮⁻¹) ∘ M_W(θ)`
directly to the kernel-level convolution identity on polynomial Borel loops, without inverting
`M_W(θ)`. -/
theorem iritaniInverseShiftIntertwining_of_kernel_eq_on_loops
    (ω : AmpleRealDivisorClass (W[X, I]).scheme)
    (degree : Index → ℕ)
    (bulk : letI := masterTargetMulAction g
      letI := masterTarget_continuousSMul g
      Index → BorelCohomologyRing F[X, I] ℂ)
    (hbulk : ∀ a q, q ≠ degree a → (bulk a) q = 0)
    (hstar :
      letI := masterTargetModObj g
      letI := masterTargetMulAction g
      letI := masterTarget_continuousSMul g
      letI := effectiveCurveAntidiagonal (W[X, I]).structureMap ω
      let KM : D[X, I] → BulkMonomial[degree] → (L[X, I] →ₗ[ℂ] L[X, I]) :=
        fun q m =>
          (equivariantFundamentalSolutionCoefficient W[X, I]
            (masterTarget_action_coordinates g) degree bulk hbulk q
            (bulkIndexExponent (d := degree) m)).restrictScalars ℂ
      let KS : D[X, I] → BulkMonomial[degree] → (L[X, I] →ₗ[ℂ] L[X, I]) :=
        masterLocalizedSeidelKernel X I r hr hcodim g degree bulk hbulk true
      ∀ (q : D[X, I]) (mb : BulkMonomial[degree]) (p : loop[X, I]),
        (∑ e ∈ Finset.antidiagonal q, ∑ p0 ∈ Finset.antidiagonal mb.1,
          ∑ t ∈ mb.2.powerset,
            oddMonomialSign degree (mb.2 \ t) t •
              (KM e.1 (p0.1, t)).comp (KS e.2 (p0.2, mb.2 \ t)))
          (borelLoopToRational F[X, I] p) =
          masterRationalShiftComp X I r hr hcodim g degree (-1)
            (fun q' m' => KM q' m' (borelLoopToRational F[X, I] p)) q mb) :
    letI := masterTargetModObj g
    letI := masterTargetMulAction g
    letI := masterTarget_continuousSMul g
    let M := @equivariantFundamentalSolutionOperator W[X, I]
      (masterTargetModObj g) (masterTargetMulAction g) (masterTarget_continuousSMul g)
      (masterTarget_action_coordinates g) ω degree bulk hbulk
    let Bminus := masterLocalizedSeidelShift X I r hr hcodim g ω degree bulk hbulk true
    let xSminus := masterRationalBulkShift X I r hr hcodim g ω degree (-1)
    M.comp Bminus = xSminus.comp M := by
  classical
  let := masterTargetModObj g
  let := masterTargetMulAction g
  let := masterTarget_continuousSMul g
  let := effectiveCurveAntidiagonal (W[X, I]).structureMap ω
  let M := @equivariantFundamentalSolutionOperator W[X, I]
    (masterTargetModObj g) (masterTargetMulAction g) (masterTarget_continuousSMul g)
    (masterTarget_action_coordinates g) ω degree bulk hbulk
  let Bminus := masterLocalizedSeidelShift X I r hr hcodim g ω degree bulk hbulk true
  let xSminus := masterRationalBulkShift X I r hr hcodim g ω degree (-1)
  let KM_A : D[X, I] → BulkMonomial[degree] →
      (L[X, I] →ₗ[HomogeneousParameterLocalization ℂ] L[X, I]) :=
    fun q m =>
      equivariantFundamentalSolutionCoefficient W[X, I]
        (masterTarget_action_coordinates g) degree bulk hbulk q
        (bulkIndexExponent (d := degree) m)
  let KM : D[X, I] → BulkMonomial[degree] → (L[X, I] →ₗ[ℂ] L[X, I]) :=
    fun q m => (KM_A q m).restrictScalars ℂ
  let KS : D[X, I] → BulkMonomial[degree] → (L[X, I] →ₗ[ℂ] L[X, I]) :=
    masterLocalizedSeidelKernel X I r hr hcodim g degree bulk hbulk true
  let KM_star_KS : D[X, I] → BulkMonomial[degree] → (L[X, I] →ₗ[ℂ] L[X, I]) :=
    fun q mb =>
      ∑ e ∈ Finset.antidiagonal q, ∑ p0 ∈ Finset.antidiagonal mb.1,
        ∑ t ∈ mb.2.powerset,
          oddMonomialSign degree (mb.2 \ t) t •
            (KM e.1 (p0.1, t)).comp (KS e.2 (p0.2, mb.2 \ t))
  obtain ⟨a, ha⟩ := (masterEffectiveOrdinaryCoordinate_exists_fibre X I r hr hcodim g).1
  obtain ⟨b_fib, hb⟩ := (masterEffectiveOrdinaryCoordinate_exists_fibre X I r hr hcodim g).2
  let CX := masterBulkShiftComponentX X I r hr hcodim g (-1)
  let CZ := masterBulkShiftComponentZ X I r hr hcodim g (-1)
  let CXt := masterBulkShiftComponentXt X I r hr hcodim g (-1)
  let ShKM : D[X, I] → BulkMonomial[degree] → (L[X, I] →ₗ[ℂ] L[X, I]) :=
    fun q m =>
      CX.comp (KM q m) +
        CZ.comp (curveTranslate a KM q m) +
        CXt.comp (curveTranslate (b_fib + a) KM q m)
  have hcan : ∀ x y z : D[X, I], x + z = y + z → x = y := fun _ _ _ h => add_right_cancel h
  have hct_eval : ∀ (δ : D[X, I]) (q : D[X, I]) (m : BulkMonomial[degree]) (v : L[X, I]),
      curveTranslate δ KM q m v = curveTranslate δ (fun q' m' => KM q' m' v) q m := by
    intro δ q m v
    by_cases h : ∃ q', q' + δ = q
    · obtain ⟨q', rfl⟩ := h
      rw [curveTranslate_add hcan, curveTranslate_add hcan]
    · rw [curveTranslate_eq_zero δ KM q m h, curveTranslate_eq_zero δ _ q m h,
        LinearMap.zero_apply]
  have hShKM_apply : ∀ (q : D[X, I]) (m : BulkMonomial[degree]) (v : L[X, I]),
      ShKM q m v =
        masterRationalShiftComp X I r hr hcodim g degree (-1) (fun q' m' => KM q' m' v) q m := by
    intro q m v
    rw [masterRationalShiftComp_neg_one_eq_translate X I r hr hcodim g degree a b_fib ha hb]
    simp only [ShKM, CX, CZ, CXt, LinearMap.add_apply, LinearMap.comp_apply, hct_eval]
  have hKM_smul : ∀ (q : D[X, I]) (m : BulkMonomial[degree])
      (s : HomogeneousParameterLocalization ℂ) (v : L[X, I]),
      KM q m (s • v) = s • KM q m v := by
    intro q m s v
    exact (KM_A q m).map_smul s v
  have hct_KM_smul : ∀ (δ : D[X, I]) (q : D[X, I]) (m : BulkMonomial[degree])
      (s : HomogeneousParameterLocalization ℂ) (v : L[X, I]),
      curveTranslate δ KM q m (s • v) = s • curveTranslate δ KM q m v := by
    intro δ q m s v
    by_cases h : ∃ q', q' + δ = q
    · obtain ⟨q', rfl⟩ := h
      rw [curveTranslate_add hcan]
      exact hKM_smul q' m s v
    · simp only [curveTranslate_eq_zero δ KM q m h, LinearMap.zero_apply, smul_zero]
  have hKS_smul : ∀ (q : D[X, I]) (m : BulkMonomial[degree])
      (s : HomogeneousParameterLocalization ℂ) (v : L[X, I]),
      KS q m (s • v) = homogeneousParameterTranslationAlgEquiv ℂ (-1) s • KS q m v := by
    intro q m s v
    simpa [KS] using masterLocalizedSeidelKernel_smul X I r hr hcodim g degree bulk hbulk
      true q m s v
  have hLHS_smul : ∀ (q : D[X, I]) (mb : BulkMonomial[degree])
      (s : HomogeneousParameterLocalization ℂ) (v : L[X, I]),
      KM_star_KS q mb (s • v) =
        homogeneousParameterTranslationAlgEquiv ℂ (-1) s • KM_star_KS q mb v := by
    intro q mb s v
    simp only [KM_star_KS, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply,
      Finset.smul_sum]
    refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun p0 _ =>
      Finset.sum_congr rfl fun t _ => ?_
    rw [hKS_smul, hKM_smul e.1 (p0.1, t), smul_comm]
  have hRHS_smul : ∀ (q : D[X, I]) (mb : BulkMonomial[degree])
      (s : HomogeneousParameterLocalization ℂ) (v : L[X, I]),
      ShKM q mb (s • v) =
        homogeneousParameterTranslationAlgEquiv ℂ (-1) s • ShKM q mb v := by
    intro q mb s v
    simp only [ShKM, CX, CZ, CXt, LinearMap.add_apply, LinearMap.comp_apply, hKM_smul, hct_KM_smul,
      masterBulkShiftComponentX_semilinear, masterBulkShiftComponentZ_semilinear,
      masterBulkShiftComponentXt_semilinear, smul_add]
  have hkernel : KM_star_KS = ShKM := by
    refine funext₂ fun q mb => LinearMap.ext fun v => ?_
    induction v using TensorProduct.inductionOn with
    | tmul s p =>
      have htmul : s ⊗ₜ[MvPolynomial Bool ℂ] p = s • borelLoopToRational F[X, I] p := by
        rw [borelLoopToRational_apply, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      rw [htmul, hLHS_smul, hRHS_smul, hShKM_apply, hstar q mb p]
    | add v₁ v₂ h₁ h₂ =>
      rw [map_add, map_add, h₁, h₂]
  refine LinearMap.ext fun f => ?_
  refine gradedNovikovBulkCoeff_ext ℂ L[X, I] Grading[X, I] D[X, I]
    (novikovCurveDegree W[X, I]) Energy[X, I, ω] degree fun q mb => ?_
  let cf : D[X, I] → BulkMonomial[degree] → L[X, I] :=
    fun q' m' => coeff[X, I, ω, degree] q' m' f
  have hM_coeff : ∀ (u : C[X, I, ω, degree]) (q' : D[X, I]) (m' : BulkMonomial[degree]),
      coeff[X, I, ω, degree] q' m' (M u) =
        bulkKernelConvolution degree KM (fun q'' m'' => coeff[X, I, ω, degree] q'' m'' u) q' m' := by
    intro u q' m'
    rw [bulkKernelConvolution_def]
    refine (@equivariantFundamentalSolutionOperator_coeff W[X, I]
      (masterTargetModObj g) (masterTargetMulAction g) (masterTarget_continuousSMul g)
      (masterTarget_action_coordinates g) ω degree bulk hbulk u q' m').trans ?_
    refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun p0 _ =>
      Finset.sum_congr rfl fun t _ => ?_
    rfl
  have hB_coeff : ∀ (q' : D[X, I]) (m' : BulkMonomial[degree]),
      coeff[X, I, ω, degree] q' m' (Bminus f) = bulkKernelConvolution degree KS cf q' m' := by
    intro q' m'
    rw [bulkKernelConvolution_def]
    exact masterLocalizedSeidelShift_coefficients X I r hr hcodim g ω degree bulk hbulk
      true f q' m'
  have hLHS : coeff[X, I, ω, degree] q mb ((M.comp Bminus) f) =
      bulkKernelConvolution degree KM_star_KS cf q mb := by
    rw [LinearMap.comp_apply, hM_coeff]
    have hfun : (fun q' m' => coeff[X, I, ω, degree] q' m' (Bminus f)) =
        bulkKernelConvolution degree KS cf := funext₂ hB_coeff
    rw [hfun, bulkKernelConvolution_assoc]
  have hRHS : coeff[X, I, ω, degree] q mb ((xSminus.comp M) f) =
      bulkKernelConvolution degree ShKM cf q mb := by
    rw [LinearMap.comp_apply,
      masterRationalBulkShift_neg_one_coeff_translate X I r hr hcodim g ω degree a b_fib ha hb]
    have hfunM : (fun q' m' => coeff[X, I, ω, degree] q' m' (M f)) =
        bulkKernelConvolution degree KM cf := funext₂ (hM_coeff f)
    rw [hM_coeff, hfunM,
      ← bulkKernelConvolution_translate_kernel degree hcan a KM cf q mb,
      ← bulkKernelConvolution_translate_kernel degree hcan (b_fib + a) KM cf q mb,
      map_bulkKernelConvolution, map_bulkKernelConvolution, map_bulkKernelConvolution,
      ← bulkKernelConvolution_add_kernel, ← bulkKernelConvolution_add_kernel]
  rw [hLHS, hRHS, hkernel]

/-! ### Part (b): Unit translations, curve-offset matches, and bulk Koszul signs for `k = +1` -/

/-- The ordinary coordinate of `masterRationalInfinityLine` has underlying lattice value
`(0, ![1, 0, 0])`. -/
theorem masterRationalInfinityLine_coord :
    (masterEffectiveOrdinaryCoordinate X I r hr hcodim g
      (masterRationalInfinityLine X I r hr hcodim g)).val = (0, ![1, 0, 0]) := by
  let : IsProper (masterBlowup X.over I).hom :=
    show IsProper (W[X, I]).structureMap from inferInstance
  rw [masterEffectiveOrdinaryCoordinate_val, masterRationalInfinityLine_val]
  exact masterInfinityLineClass_coord X I r hr hcodim g

/-- On the `X` fixed component, translating the `k = +1` section factor `1` by `-1` equals the
`X` Chern multiplier at `-1` times the inverse `X` Euler unit. -/
theorem seidelNegSectionFactor_translate_X
    (X : Over S) [AlgebraicGeometry.IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (I : X.left.IdealSheafData) [AlgebraicGeometry.IsIntegral I.subscheme]
    [Smooth (I.subschemeι ≫ X.hom)] (r : ℕ) (hr : 2 ≤ r)
    (hcodim : ∀ z : I.subscheme, ∃ m : ℕ,
      (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X I
      ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩) :
    letI : MulAction ℂˣ (ComplexPoint X) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint X))
    letI : ContinuousSMul ℂˣ (ComplexPoint X) := trivialTorusAction_continuousSMul (ComplexPoint X)
    let Xf := seidelNormalFactorXUnit X I r hr hcodim g
    localizedBorelTranslate (ComplexPoint X) (fun _ _ => rfl) (-1) 1 =
      (iritaniChernMultiplier
        (R := Subring.center (LocalizedBorelLoopCohomology (ComplexPoint X) ℂ))
        Xf (-1)).1.1 * ((Xf 0)⁻¹).1.1 := by
  let : MulAction ℂˣ (ComplexPoint X) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint X))
  let : ContinuousSMul ℂˣ (ComplexPoint X) := trivialTorusAction_continuousSMul (ComplexPoint X)
  let Xf := seidelNormalFactorXUnit X I r hr hcodim g
  have hgoal : localizedBorelTranslate (ComplexPoint X) (fun _ _ => rfl) (-1) 1 =
      (iritaniChernMultiplier
        (R := Subring.center (LocalizedBorelLoopCohomology (ComplexPoint X) ℂ))
        Xf (-1)).1.1 * ((Xf 0)⁻¹).1.1 := by
    rw [map_one, iritaniChernMultiplier_neg_one]
    exact (congrArg (fun u : (Subring.center (LocalizedBorelLoopCohomology (ComplexPoint X) ℂ))ˣ =>
      u.1.1) (mul_inv_cancel (Xf 0))).symm
  exact hgoal

/-- On the `Z` fixed component, translating the `k = +1` section factor `(Zp 0 * Zp (-1))⁻¹` by
`-1` equals the product of the `Z` Chern multipliers at `(-1, 1)` times the inverse `Z` Euler
unit `(Zn 0 * Zp 0)⁻¹`. -/
theorem seidelNegSectionFactor_translate_Z
    (X : Over S) [AlgebraicGeometry.IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (I : X.left.IdealSheafData) [AlgebraicGeometry.IsIntegral I.subscheme]
    [Smooth (I.subschemeι ≫ X.hom)] (r : ℕ) (hr : 2 ≤ r)
    (hcodim : ∀ z : I.subscheme, ∃ m : ℕ,
      (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X I
      ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩) :
    letI : MulAction ℂˣ (ComplexPoint Zc[X, I]) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Zc[X, I]))
    letI : ContinuousSMul ℂˣ (ComplexPoint Zc[X, I]) :=
      trivialTorusAction_continuousSMul (ComplexPoint Zc[X, I])
    let Zn := seidelNormalFactorZNegUnit X I r hr hcodim g
    let Zp := seidelNormalFactorZPosUnit X I r hr hcodim g
    localizedBorelTranslate (ComplexPoint Zc[X, I]) (fun _ _ => rfl) (-1)
        (((Zp 0 * Zp (-1))⁻¹).1.1) =
      ((iritaniChernMultiplier
        (R := Subring.center (LocalizedBorelLoopCohomology (ComplexPoint Zc[X, I]) ℂ))
        Zn (-1)).1.1 *
      (iritaniChernMultiplier
        (R := Subring.center (LocalizedBorelLoopCohomology (ComplexPoint Zc[X, I]) ℂ))
        Zp 1).1.1) *
        ((Zn 0 * Zp 0)⁻¹).1.1 := by
  let : MulAction ℂˣ (ComplexPoint Zc[X, I]) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Zc[X, I]))
  let : ContinuousSMul ℂˣ (ComplexPoint Zc[X, I]) :=
    trivialTorusAction_continuousSMul (ComplexPoint Zc[X, I])
  let Zn := seidelNormalFactorZNegUnit X I r hr hcodim g
  let Zp := seidelNormalFactorZPosUnit X I r hr hcodim g
  let Tr := localizedBorelTranslate (ComplexPoint Zc[X, I]) (fun _ _ => rfl) (-1)
  have hZp_val : ∀ c : ℤ, (Zp c).1.1 = masterNormalFactorZPos X I c := fun c => by
    dsimp only [Zp]
    rw [seidelNormalFactorZPosUnit_def]
    exact congrArg Subtype.val (IsUnit.unit_spec _)
  have hZp_tr : ∀ c : ℤ, Tr (Zp c).1.1 = (Zp (c + 1)).1.1 := fun c => by
    rw [hZp_val, hZp_val]
    simpa [Tr, sub_neg_eq_add] using (masterNormalFactors_translate X I g (-1) c).2.1
  have hprod_tr : Tr (Zp 0 * Zp (-1)).1.1 = (Zp 1 * Zp 0).1.1 := by
    change Tr ((Zp 0).1.1 * (Zp (-1)).1.1) = (Zp 1).1.1 * (Zp 0).1.1
    rw [map_mul, hZp_tr 0, hZp_tr (-1)]
    norm_num
  have hinv_tr : Tr (((Zp 0 * Zp (-1))⁻¹).1.1) = ((Zp 1 * Zp 0)⁻¹).1.1 := by
    have hmul : Tr (((Zp 0 * Zp (-1))⁻¹).1.1) * (Zp 1 * Zp 0).1.1 = 1 := by
      rw [← hprod_tr, ← map_mul]
      have h1 : (((Zp 0 * Zp (-1))⁻¹).1.1) * (Zp 0 * Zp (-1)).1.1 = 1 :=
        congrArg (fun u : (Subring.center (LocalizedBorelLoopCohomology (ComplexPoint Zc[X, I]) ℂ))ˣ =>
          u.1.1) (inv_mul_cancel (Zp 0 * Zp (-1)))
      rw [h1, map_one]
    have h2 : (Zp 1 * Zp 0).1.1 * ((Zp 1 * Zp 0)⁻¹).1.1 = 1 :=
      congrArg (fun u : (Subring.center (LocalizedBorelLoopCohomology (ComplexPoint Zc[X, I]) ℂ))ˣ =>
        u.1.1) (mul_inv_cancel (Zp 1 * Zp 0))
    calc Tr (((Zp 0 * Zp (-1))⁻¹).1.1)
        = Tr (((Zp 0 * Zp (-1))⁻¹).1.1) * 1 := (mul_one _).symm
      _ = Tr (((Zp 0 * Zp (-1))⁻¹).1.1) * ((Zp 1 * Zp 0).1.1 * ((Zp 1 * Zp 0)⁻¹).1.1) := by
          rw [h2]
      _ = (Tr (((Zp 0 * Zp (-1))⁻¹).1.1) * (Zp 1 * Zp 0).1.1) * ((Zp 1 * Zp 0)⁻¹).1.1 := by
          rw [mul_assoc]
      _ = ((Zp 1 * Zp 0)⁻¹).1.1 := by rw [hmul, one_mul]
  have hgoal : Tr (((Zp 0 * Zp (-1))⁻¹).1.1) =
      ((iritaniChernMultiplier
        (R := Subring.center (LocalizedBorelLoopCohomology (ComplexPoint Zc[X, I]) ℂ))
        Zn (-1)).1.1 *
      (iritaniChernMultiplier
        (R := Subring.center (LocalizedBorelLoopCohomology (ComplexPoint Zc[X, I]) ℂ))
        Zp 1).1.1) *
        ((Zn 0 * Zp 0)⁻¹).1.1 := by
    rw [hinv_tr, iritaniChernMultiplier_neg_one, iritaniChernMultiplier_one]
    have hcomm {B : Type} [Ring B] (a b c : (Subring.center B)ˣ) :
        ((a * b)⁻¹).1.1 = (c.1.1 * (a⁻¹).1.1) * ((c * b)⁻¹).1.1 := by
      have h : (c * a⁻¹) * (c * b)⁻¹ = (a * b)⁻¹ := by
        apply eq_inv_of_mul_eq_one_right
        have ha : a * a⁻¹ = 1 := mul_inv_cancel a
        have hcb : (c * b) * (c * b)⁻¹ = 1 := mul_inv_cancel (c * b)
        calc (a * b) * ((c * a⁻¹) * (c * b)⁻¹)
            = (a * a⁻¹) * ((c * b) * (c * b)⁻¹) := by ac_rfl
          _ = 1 * 1 := by rw [ha, hcb]
          _ = 1 := one_mul 1
      exact congrArg (fun u : (Subring.center B)ˣ => u.1.1) h.symm
    exact hcomm (Zp 1) (Zp 0) (Zn 0)
  exact hgoal

/-- On the strict-transform fixed component `Xt`, translating the `k = +1` section factor
`(Tf 0 * Tf (-1))⁻¹` by `-1` equals the `Xt` Chern multiplier at `1` times the inverse `Xt`
Euler unit `(Tf 0)⁻¹`. -/
theorem seidelNegSectionFactor_translate_Xt
    (X : Over S) [AlgebraicGeometry.IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (I : X.left.IdealSheafData) [AlgebraicGeometry.IsIntegral I.subscheme]
    [Smooth (I.subschemeι ≫ X.hom)] (r : ℕ) (hr : 2 ≤ r)
    (hcodim : ∀ z : I.subscheme, ∃ m : ℕ,
      (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X I
      ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩) :
    letI : MulAction ℂˣ (ComplexPoint Blc[X, I]) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Blc[X, I]))
    letI : ContinuousSMul ℂˣ (ComplexPoint Blc[X, I]) :=
      trivialTorusAction_continuousSMul (ComplexPoint Blc[X, I])
    let Tf := seidelNormalFactorXtUnit X I r hr hcodim g
    localizedBorelTranslate (ComplexPoint Blc[X, I]) (fun _ _ => rfl) (-1)
        (((Tf 0 * Tf (-1))⁻¹).1.1) =
      (iritaniChernMultiplier
        (R := Subring.center (LocalizedBorelLoopCohomology (ComplexPoint Blc[X, I]) ℂ))
        Tf 1).1.1 * ((Tf 0)⁻¹).1.1 := by
  let : MulAction ℂˣ (ComplexPoint Blc[X, I]) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Blc[X, I]))
  let : ContinuousSMul ℂˣ (ComplexPoint Blc[X, I]) :=
    trivialTorusAction_continuousSMul (ComplexPoint Blc[X, I])
  let Tf := seidelNormalFactorXtUnit X I r hr hcodim g
  let Tr := localizedBorelTranslate (ComplexPoint Blc[X, I]) (fun _ _ => rfl) (-1)
  have hTf_val : ∀ c : ℤ, (Tf c).1.1 = masterNormalFactorXt X I g c := fun c => by
    dsimp only [Tf]
    rw [seidelNormalFactorXtUnit_def]
    exact congrArg Subtype.val (IsUnit.unit_spec _)
  have hTf_tr : ∀ c : ℤ, Tr (Tf c).1.1 = (Tf (c + 1)).1.1 := fun c => by
    rw [hTf_val, hTf_val]
    simpa [Tr, sub_neg_eq_add] using (masterNormalFactors_translate X I g (-1) c).2.2.2
  have hprod_tr : Tr (Tf 0 * Tf (-1)).1.1 = (Tf 1 * Tf 0).1.1 := by
    change Tr ((Tf 0).1.1 * (Tf (-1)).1.1) = (Tf 1).1.1 * (Tf 0).1.1
    rw [map_mul, hTf_tr 0, hTf_tr (-1)]
    norm_num
  have hinv_tr : Tr (((Tf 0 * Tf (-1))⁻¹).1.1) = ((Tf 1 * Tf 0)⁻¹).1.1 := by
    have hmul : Tr (((Tf 0 * Tf (-1))⁻¹).1.1) * (Tf 1 * Tf 0).1.1 = 1 := by
      rw [← hprod_tr, ← map_mul]
      have h1 : (((Tf 0 * Tf (-1))⁻¹).1.1) * (Tf 0 * Tf (-1)).1.1 = 1 :=
        congrArg (fun u : (Subring.center (LocalizedBorelLoopCohomology (ComplexPoint Blc[X, I]) ℂ))ˣ =>
          u.1.1) (inv_mul_cancel (Tf 0 * Tf (-1)))
      rw [h1, map_one]
    have h2 : (Tf 1 * Tf 0).1.1 * ((Tf 1 * Tf 0)⁻¹).1.1 = 1 :=
      congrArg (fun u : (Subring.center (LocalizedBorelLoopCohomology (ComplexPoint Blc[X, I]) ℂ))ˣ =>
        u.1.1) (mul_inv_cancel (Tf 1 * Tf 0))
    calc Tr (((Tf 0 * Tf (-1))⁻¹).1.1)
        = Tr (((Tf 0 * Tf (-1))⁻¹).1.1) * 1 := (mul_one _).symm
      _ = Tr (((Tf 0 * Tf (-1))⁻¹).1.1) * ((Tf 1 * Tf 0).1.1 * ((Tf 1 * Tf 0)⁻¹).1.1) := by
          rw [h2]
      _ = (Tr (((Tf 0 * Tf (-1))⁻¹).1.1) * (Tf 1 * Tf 0).1.1) * ((Tf 1 * Tf 0)⁻¹).1.1 := by
          rw [mul_assoc]
      _ = ((Tf 1 * Tf 0)⁻¹).1.1 := by rw [hmul, one_mul]
  have hgoal : Tr (((Tf 0 * Tf (-1))⁻¹).1.1) =
      (iritaniChernMultiplier
        (R := Subring.center (LocalizedBorelLoopCohomology (ComplexPoint Blc[X, I]) ℂ))
        Tf 1).1.1 * ((Tf 0)⁻¹).1.1 := by
    rw [hinv_tr, iritaniChernMultiplier_one]
    have hcomm {B : Type} [Ring B] (a b : (Subring.center B)ˣ) :
        ((a * b)⁻¹).1.1 = (a⁻¹).1.1 * (b⁻¹).1.1 := by
      have h : a⁻¹ * b⁻¹ = (a * b)⁻¹ := by
        apply eq_inv_of_mul_eq_one_right
        have ha : a * a⁻¹ = 1 := mul_inv_cancel a
        have hb : b * b⁻¹ = 1 := mul_inv_cancel b
        calc (a * b) * (a⁻¹ * b⁻¹)
            = (a * a⁻¹) * (b * b⁻¹) := by ac_rfl
          _ = 1 * 1 := by rw [ha, hb]
          _ = 1 := one_mul 1
      exact congrArg (fun u : (Subring.center B)ˣ => u.1.1) h.symm
    exact hcomm (Tf 1) (Tf 0)
  exact hgoal

/-- Curve-offset match on the `X` component for `k = +1` and `d_loc = coord q - x`:
`coord d1 + coord d2 = d_loc - δ_X` iff `d1 + d2 = q`. -/
theorem seidelNegCoordMatch_X (q d1 d2 : D[X, I]) :
    let coord (d : D[X, I]) : MasterCurveCoordinate N₁[X.over] :=
      (MasterCurveCoordinate.finAddEquiv N₁[X.over]).symm
        (masterEffectiveOrdinaryCoordinate X I r hr hcodim g d).val
    let d_loc := coord q - coord (masterRationalInfinityLine X I r hr hcodim g)
    let δ₀ : MasterCurveCoordinate N₁[X.over] :=
      MasterCurveCoordinate.mk 0 0 0 (-1) + masterSectionClass .X 1
    coord d1 + coord d2 = d_loc - δ₀ ↔ d1 + d2 = q := by
  dsimp only
  let e := MasterCurveCoordinate.finAddEquiv N₁[X.over]
  have hiff : e.symm (masterEffectiveOrdinaryCoordinate X I r hr hcodim g d1).val +
        e.symm (masterEffectiveOrdinaryCoordinate X I r hr hcodim g d2).val =
      e.symm (masterEffectiveOrdinaryCoordinate X I r hr hcodim g q).val -
        e.symm (masterEffectiveOrdinaryCoordinate X I r hr hcodim g
          (masterRationalInfinityLine X I r hr hcodim g)).val -
        (MasterCurveCoordinate.mk 0 0 0 (-1) + masterSectionClass .X 1) ↔
      (masterEffectiveOrdinaryCoordinate X I r hr hcodim g (d1 + d2)).val =
        (masterEffectiveOrdinaryCoordinate X I r hr hcodim g q).val := by
    rw [← e.injective.eq_iff, map_add, map_sub, map_sub, map_add,
      e.apply_symm_apply, e.apply_symm_apply, e.apply_symm_apply, e.apply_symm_apply,
      masterRationalInfinityLine_coord X I r hr hcodim g,
      masterSectionClass_X,
      MasterCurveCoordinate.finAddEquiv_apply, MasterCurveCoordinate.finAddEquiv_apply]
    have hadd : (masterEffectiveOrdinaryCoordinate X I r hr hcodim g d1).val +
        (masterEffectiveOrdinaryCoordinate X I r hr hcodim g d2).val =
        (masterEffectiveOrdinaryCoordinate X I r hr hcodim g (d1 + d2)).val := by
      rw [masterEffectiveOrdinaryCoordinate_add]
      rfl
    have hcancel : (masterEffectiveOrdinaryCoordinate X I r hr hcodim g q).val -
        ((0 : N₁[X.over]), ![(1 : ℤ), 0, 0]) -
        (((0 : N₁[X.over]), ![(0 : ℤ), 0, -1]) + ((0 : N₁[X.over]), ![-(1 : ℤ), 0, 1])) =
        (masterEffectiveOrdinaryCoordinate X I r hr hcodim g q).val := by
      apply Prod.ext
      · simp
      · funext i
        fin_cases i <;> dsimp [Pi.sub_apply, Pi.add_apply] <;> omega
    rw [hadd, hcancel]
  exact hiff.trans ⟨fun h => masterEffectiveOrdinaryCoordinate_injective X I r hr hcodim g
    (Subtype.ext h), fun h => by rw [h]⟩

/-- Curve-offset match on the `Z` component for `k = +1` and `d_loc = coord q - x`:
`coord d1 + coord d2 = d_loc - δ_Z` iff `(d1 + a) + d2 = q`, where `c(a) = x - y`. -/
theorem seidelNegCoordMatch_Z (a : D[X, I])
    (ha : masterEffectiveOrdinaryCoordinate X I r hr hcodim g a =
      (⟨(0, ![1, 0, 0]), rfl⟩ : masterOrdinaryCoordinateSubgroup N₁[X.over]) -
        (⟨(0, ![0, 1, 0]), rfl⟩ : masterOrdinaryCoordinateSubgroup N₁[X.over]))
    (q d1 d2 : D[X, I]) :
    let coord (d : D[X, I]) : MasterCurveCoordinate N₁[X.over] :=
      (MasterCurveCoordinate.finAddEquiv N₁[X.over]).symm
        (masterEffectiveOrdinaryCoordinate X I r hr hcodim g d).val
    let d_loc := coord q - coord (masterRationalInfinityLine X I r hr hcodim g)
    let δ₁ : MasterCurveCoordinate N₁[X.over] :=
      MasterCurveCoordinate.mk 0 0 0 (-1) + masterSectionClass .Z 1
    coord d1 + coord d2 = d_loc - δ₁ ↔ (d1 + a) + d2 = q := by
  dsimp only
  let e := MasterCurveCoordinate.finAddEquiv N₁[X.over]
  have ha_val : (masterEffectiveOrdinaryCoordinate X I r hr hcodim g a).val =
      ((0 : N₁[X.over]), ![(1 : ℤ), -1, 0]) := by
    rw [ha]
    apply Prod.ext
    · simp
    · funext i
      fin_cases i <;> rfl
  have hiff : e.symm (masterEffectiveOrdinaryCoordinate X I r hr hcodim g d1).val +
        e.symm (masterEffectiveOrdinaryCoordinate X I r hr hcodim g d2).val =
      e.symm (masterEffectiveOrdinaryCoordinate X I r hr hcodim g q).val -
        e.symm (masterEffectiveOrdinaryCoordinate X I r hr hcodim g
          (masterRationalInfinityLine X I r hr hcodim g)).val -
        (MasterCurveCoordinate.mk 0 0 0 (-1) + masterSectionClass .Z 1) ↔
      (masterEffectiveOrdinaryCoordinate X I r hr hcodim g ((d1 + a) + d2)).val =
        (masterEffectiveOrdinaryCoordinate X I r hr hcodim g q).val := by
    rw [← e.injective.eq_iff, map_add, map_sub, map_sub, map_add,
      e.apply_symm_apply, e.apply_symm_apply, e.apply_symm_apply, e.apply_symm_apply,
      masterRationalInfinityLine_coord X I r hr hcodim g,
      masterSectionClass_Z,
      MasterCurveCoordinate.finAddEquiv_apply, MasterCurveCoordinate.finAddEquiv_apply]
    have hshift : ((0 : N₁[X.over]), ![(1 : ℤ), 0, 0]) +
        (((0 : N₁[X.over]), ![(0 : ℤ), 0, -1]) + ((0 : N₁[X.over]), ![(0 : ℤ), -1, 1])) =
        (masterEffectiveOrdinaryCoordinate X I r hr hcodim g a).val := by
      rw [ha_val]
      apply Prod.ext
      · simp
      · funext i
        fin_cases i <;> rfl
    rw [sub_sub, hshift, eq_sub_iff_add_eq]
    have hadd : (masterEffectiveOrdinaryCoordinate X I r hr hcodim g d1).val +
        (masterEffectiveOrdinaryCoordinate X I r hr hcodim g d2).val +
        (masterEffectiveOrdinaryCoordinate X I r hr hcodim g a).val =
        (masterEffectiveOrdinaryCoordinate X I r hr hcodim g ((d1 + a) + d2)).val := by
      rw [masterEffectiveOrdinaryCoordinate_add, masterEffectiveOrdinaryCoordinate_add]
      show (masterEffectiveOrdinaryCoordinate X I r hr hcodim g d1).val +
          (masterEffectiveOrdinaryCoordinate X I r hr hcodim g d2).val +
          (masterEffectiveOrdinaryCoordinate X I r hr hcodim g a).val =
        (masterEffectiveOrdinaryCoordinate X I r hr hcodim g d1).val +
          (masterEffectiveOrdinaryCoordinate X I r hr hcodim g a).val +
          (masterEffectiveOrdinaryCoordinate X I r hr hcodim g d2).val
      exact add_right_comm _ _ _
    rw [hadd]
  exact hiff.trans ⟨fun h => masterEffectiveOrdinaryCoordinate_injective X I r hr hcodim g
    (Subtype.ext h), fun h => by rw [h]⟩

/-- Curve-offset match on the strict-transform component `Xt` for `k = +1` and
`d_loc = coord q - x`: `coord d1 + coord d2 = d_loc - δ_Xt` iff `(d1 + (b_fib + a)) + d2 = q`,
where `c(a) = x - y` and `c(b_fib) = y`. -/
theorem seidelNegCoordMatch_Xt (a b_fib : D[X, I])
    (ha : masterEffectiveOrdinaryCoordinate X I r hr hcodim g a =
      (⟨(0, ![1, 0, 0]), rfl⟩ : masterOrdinaryCoordinateSubgroup N₁[X.over]) -
        (⟨(0, ![0, 1, 0]), rfl⟩ : masterOrdinaryCoordinateSubgroup N₁[X.over]))
    (hb : masterEffectiveOrdinaryCoordinate X I r hr hcodim g b_fib =
      (⟨(0, ![0, 1, 0]), rfl⟩ : masterOrdinaryCoordinateSubgroup N₁[X.over]))
    (q d1 d2 : D[X, I]) :
    let coord (d : D[X, I]) : MasterCurveCoordinate N₁[X.over] :=
      (MasterCurveCoordinate.finAddEquiv N₁[X.over]).symm
        (masterEffectiveOrdinaryCoordinate X I r hr hcodim g d).val
    let d_loc := coord q - coord (masterRationalInfinityLine X I r hr hcodim g)
    let δ₂ : MasterCurveCoordinate N₁[X.over] :=
      MasterCurveCoordinate.mk 0 0 0 (-1) + masterSectionClass .Xt 1
    coord d1 + coord d2 = d_loc - δ₂ ↔ (d1 + (b_fib + a)) + d2 = q := by
  dsimp only
  let e := MasterCurveCoordinate.finAddEquiv N₁[X.over]
  have hba_val : (masterEffectiveOrdinaryCoordinate X I r hr hcodim g (b_fib + a)).val =
      ((0 : N₁[X.over]), ![(1 : ℤ), 0, 0]) := by
    rw [masterEffectiveOrdinaryCoordinate_add, ha, hb, add_sub_cancel]
  have hiff : e.symm (masterEffectiveOrdinaryCoordinate X I r hr hcodim g d1).val +
        e.symm (masterEffectiveOrdinaryCoordinate X I r hr hcodim g d2).val =
      e.symm (masterEffectiveOrdinaryCoordinate X I r hr hcodim g q).val -
        e.symm (masterEffectiveOrdinaryCoordinate X I r hr hcodim g
          (masterRationalInfinityLine X I r hr hcodim g)).val -
        (MasterCurveCoordinate.mk 0 0 0 (-1) + masterSectionClass .Xt 1) ↔
      (masterEffectiveOrdinaryCoordinate X I r hr hcodim g ((d1 + (b_fib + a)) + d2)).val =
        (masterEffectiveOrdinaryCoordinate X I r hr hcodim g q).val := by
    rw [← e.injective.eq_iff, map_add, map_sub, map_sub, map_add,
      e.apply_symm_apply, e.apply_symm_apply, e.apply_symm_apply, e.apply_symm_apply,
      masterRationalInfinityLine_coord X I r hr hcodim g,
      masterSectionClass_Xt,
      MasterCurveCoordinate.finAddEquiv_apply, MasterCurveCoordinate.finAddEquiv_apply]
    have hshift : ((0 : N₁[X.over]), ![(1 : ℤ), 0, 0]) +
        (((0 : N₁[X.over]), ![(0 : ℤ), 0, -1]) + ((0 : N₁[X.over]), ![(0 : ℤ), 0, 1])) =
        (masterEffectiveOrdinaryCoordinate X I r hr hcodim g (b_fib + a)).val := by
      rw [hba_val]
      apply Prod.ext
      · simp
      · funext i
        fin_cases i <;> rfl
    rw [sub_sub, hshift, eq_sub_iff_add_eq]
    have hadd : (masterEffectiveOrdinaryCoordinate X I r hr hcodim g d1).val +
        (masterEffectiveOrdinaryCoordinate X I r hr hcodim g d2).val +
        (masterEffectiveOrdinaryCoordinate X I r hr hcodim g (b_fib + a)).val =
        (masterEffectiveOrdinaryCoordinate X I r hr hcodim g ((d1 + (b_fib + a)) + d2)).val := by
      rw [masterEffectiveOrdinaryCoordinate_add X I r hr hcodim g (d1 + (b_fib + a)) d2,
        masterEffectiveOrdinaryCoordinate_add X I r hr hcodim g d1 (b_fib + a)]
      show (masterEffectiveOrdinaryCoordinate X I r hr hcodim g d1).val +
          (masterEffectiveOrdinaryCoordinate X I r hr hcodim g d2).val +
          (masterEffectiveOrdinaryCoordinate X I r hr hcodim g (b_fib + a)).val =
        (masterEffectiveOrdinaryCoordinate X I r hr hcodim g d1).val +
          (masterEffectiveOrdinaryCoordinate X I r hr hcodim g (b_fib + a)).val +
          (masterEffectiveOrdinaryCoordinate X I r hr hcodim g d2).val
      exact add_right_comm _ _ _
    rw [hadd]
  exact hiff.trans ⟨fun h => masterEffectiveOrdinaryCoordinate_injective X I r hr hcodim g
    (Subtype.ext h), fun h => by rw [h]⟩

/-- Splitting the total bulk multi-index `bulkIndexExponent mb` into a sum of two bulk
multi-indices is equivalent to splitting the even exponents and partitioning the odd support into
two disjoint subsets. -/
theorem seidelBulkSplit_iff (degree : Index → ℕ) (m1 m2 mb : BulkMonomial[degree]) :
    bulkIndexExponent (d := degree) m1 + bulkIndexExponent (d := degree) m2 =
        bulkIndexExponent (d := degree) mb ↔
      m1.1 + m2.1 = mb.1 ∧ Disjoint m1.2 m2.2 ∧ m1.2 ∪ m2.2 = mb.2 := by
  classical
  constructor
  · intro h
    refine ⟨?_, ?_, ?_⟩
    · ext a
      have ha := congrArg (fun f : Index →₀ ℕ => f a.1) h
      rw [Finsupp.add_apply, bulkIndexExponent_apply_even, bulkIndexExponent_apply_even,
        bulkIndexExponent_apply_even] at ha
      exact ha
    · rw [Finset.disjoint_left]
      intro a ha1 ha2
      have ha := congrArg (fun f : Index →₀ ℕ => f a.1) h
      rw [Finsupp.add_apply, bulkIndexExponent_apply_odd, bulkIndexExponent_apply_odd,
        bulkIndexExponent_apply_odd, ite_eq_left ha1, ite_eq_left ha2] at ha
      by_cases hb : a ∈ mb.2
      · simp [hb] at ha
      · simp [hb] at ha
    · ext a
      have ha := congrArg (fun f : Index →₀ ℕ => f a.1) h
      rw [Finsupp.add_apply, bulkIndexExponent_apply_odd, bulkIndexExponent_apply_odd,
        bulkIndexExponent_apply_odd] at ha
      simp only [Finset.mem_union]
      by_cases h1 : a ∈ m1.2 <;> by_cases h2 : a ∈ m2.2 <;> by_cases hb : a ∈ mb.2 <;>
        simp [h1, h2, hb] at ha ⊢
  · rintro ⟨heven, hdisj, hunion⟩
    ext a
    rcases Nat.even_or_odd (degree a) with ha | ha
    · let a' : EvenIdx[degree] := ⟨a, ha⟩
      rw [Finsupp.add_apply,
        bulkIndexExponent_apply_even degree m1 a',
        bulkIndexExponent_apply_even degree m2 a',
        bulkIndexExponent_apply_even degree mb a', ← Finsupp.add_apply, heven]
    · let a' : OddIdx[degree] := ⟨a, ha⟩
      rw [Finsupp.add_apply,
        bulkIndexExponent_apply_odd degree m1 a',
        bulkIndexExponent_apply_odd degree m2 a',
        bulkIndexExponent_apply_odd degree mb a', ← hunion]
      by_cases h1 : a' ∈ m1.2
      · have h2 : a' ∉ m2.2 := Finset.disjoint_left.mp hdisj h1
        simp [h1, h2]
      · by_cases h2 : a' ∈ m2.2
        · simp [h1, h2]
        · simp [h1, h2]

/-- The Koszul sign of concatenating the sorted words of two bulk monomials equals
`oddMonomialSign degree m1.2 m2.2`. -/
theorem seidelBulkSplit_koszulSign (degree : Index → ℕ) (m1 m2 : BulkMonomial[degree]) :
    bulkKoszulSign (fun a => (degree a : ℤ))
        ((bulkIndexExponent (d := degree) m1).toMultiset.sort (· ≤ ·) ++
         (bulkIndexExponent (d := degree) m2).toMultiset.sort (· ≤ ·)).get =
      oddMonomialSign degree m1.2 m2.2 := by
  classical
  rw [bulkKoszulSign_append_get, bulkKoszulSign_sort_get, bulkKoszulSign_sort_get,
    one_mul, one_mul, oddMonomialSign_def]
  have hle : ∀ (m : BulkMonomial[degree]) (a : Index),
      Odd (degree a) → bulkIndexExponent (d := degree) m a ≤ 1 := by
    intro m a ha
    rw [bulkIndexExponent_apply_odd degree m ⟨a, ha⟩]
    split_ifs <;> omega
  have hsub : ∀ m : BulkMonomial[degree],
      ((bulkIndexExponent (d := degree) m).support.filter (fun a => Odd (degree a))).subtype
          (fun a => Odd (degree a)) = m.2 := by
    intro m
    ext a
    simp only [Finset.mem_subtype, Finset.mem_filter, Finsupp.mem_support_iff, a.2, and_true]
    rw [bulkIndexExponent_apply_odd degree m a]
    by_cases h : a ∈ m.2 <;> simp [h]
  have hcross := monomialCrossCount_sort_eq_koszulExponent
    (p := fun a : Index => Odd (degree a)) (w := fun a => (degree a : ℤ))
    (fun a => Int.odd_natCast (degree a))
    (bulkIndexExponent (d := degree) m1) (bulkIndexExponent (d := degree) m2)
    (hle m1) (hle m2)
  rw [hsub m1, hsub m2] at hcross
  rw [hcross]

end HodgeAtoms

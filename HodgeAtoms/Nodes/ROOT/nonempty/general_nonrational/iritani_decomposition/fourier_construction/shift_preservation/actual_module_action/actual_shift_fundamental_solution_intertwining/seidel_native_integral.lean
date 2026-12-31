module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.forward_section_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.inverse_section_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.seidel_pairing_localization_formula.two_torus_end_coefficient
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.seidel_pairing_localization_formula.finite_support
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.seidel_master_component.api
public import HodgeAtoms.Nodes.«def».iritani.master_rational_bulk_slice
public import HodgeAtoms.Nodes.«def».iritani_actual_extended_seidel_shift
public import HodgeAtoms.Nodes.«def».iritani_actual_extended_seidel_shift.child3
public import HodgeAtoms.Nodes.«def».iritani.seidel_section_factor.normal_factor_units
public import HodgeAtoms.Nodes.change.complexify_fixed_borel_coefficients
public import HodgeAtoms.Nodes.change.localized_fixed_borel_integral
public import HodgeAtoms.Nodes.change.descendant_bulk_coefficient
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.structure_constants.bulk_coefficient_bookkeeping.coefficient_finiteness_public.bulkKoszulSign
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.topological_duality.complex_chart_tau_orientation
public import HodgeAtoms.Nodes.«def».iritani.master_equivariant_target_public.masterTarget_action_coordinates
public import HodgeAtoms.Nodes.«def».iritani.borel_trivial_action_localized_equiv_public.homogeneousParameterTranslationAlgEquiv
public import HodgeAtoms.Nodes.«def».iritani.master_normal_grothendieck_chern_public.ordinaryCohomologyPullback
public import HodgeAtoms.Nodes.«def».stack_layer.split_torus_over_spec_iso

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.native_pairing
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.localized_pairing.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.equivariance_clause_public.smoothCenterBlowupVariety_over

public noncomputable section

open AlgebraicGeometry AlgebraicTopology.Singular CategoryTheory TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces HodgeAtoms.Stack MonoidalCategory CartesianMonoidalCategory
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring
open scoped MonObj TensorProduct Manifold ContDiff BigOperators

namespace HodgeAtoms

set_option quotPrecheck false
set_option cleanup.letToHave false
local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "G" => TauCeti.SplitTorus.groupScheme ℂ (ULift.{0} (Fin 2))
local notation "Space(" V ")" => (Over.post AlgSpace.ofScheme).obj V
local notation "An(" V ")" => complexAlgebraicSpaceRealization.obj (Space(V))

local notation "LocH(" V ")" => (HomogeneousParameterLocalization ℂ) ⊗[ℚ] OrdinaryCohomologyRing (An(V)) ℚ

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
local notation "D[" X ", " I "]" => effectiveNumericalCurveClasses (W[X, I]).structureMap
local notation "N₁[" X "]" => oneCycleGroup (X).left ⧸
  (⨅ L : InvertibleSheaf (X).left, (oneCyclePairing (X).hom L).ker)

local notation "L[" X ", " I "]" => LocalizedBorelLoopCohomology F[X, I] ℂ
local notation "BulkMonomial[" degree "]" =>
  (({a : Index // Even (degree a)} →₀ ℕ) × Finset {a : Index // Odd (degree a)})
local notation "A" => HomogeneousParameterLocalization ℂ

attribute [local instance] Classical.propDecidable

set_option linter.style.haveILetI false
local notation "Zc[" X "," I "]" => Over.mk ((I).subschemeι ≫ (X).hom)
local notation "Blc[" X "," I "]" => Over.mk ((I).blowUpπ ≫ (X).hom)

variable (degree : Index → ℕ)
  (bulk : Index → @BorelCohomologyRing F[X, I] inferInstance (masterTargetMulAction g)
    (masterTarget_continuousSMul g) ℂ inferInstance)
  (hbulk : ∀ a q, q ≠ degree a → (bulk a) q = 0)

local notation "loop[" X ", " I "]" => BorelLoopCohomologyRing F[X, I] ℂ
local notation "P" => MvPolynomial Bool ℂ


/-- On each fixed component at either unit weight, transport the rational localized integral of a parity-twisted pair with the section Euler factor to the master component integral. The native images of the inputs are the first restriction and the translated flip of the second restriction. -/
@[blueprint "HodgeAtoms.seidelNativeComponentIntegral"]
theorem seidelNativeComponentIntegral
    (k : ℤ) (hk : k = -1 ∨ k = 1) :
    let Y := masterEquivariantTarget X I
    letI := masterTargetMulAction g
    letI := masterTarget_continuousSMul g
    letI : MulAction ℂˣ (ComplexPoint (masterBlowup X.over I)) := masterTargetMulAction g
    letI : ModObj (T).X Y.over := g.action
    letI := masterTargetModObj g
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
    let hT : IsSplitTorusOver T := ⟨Fin 1, inferInstance, ⟨(splitTorusOverSpecIso ℂ _).symm⟩⟩
    let D := effectiveNumericalCurveClasses Y.structureMap
    let label : Fin 3 → MasterFixedComponent := ![.X, .Z, .Xt]
    let F (j : Fin 3) := (seidelMasterComponent g (label j)).1
    let i (j : Fin 3) : F j ⟶ Y.over := (seidelMasterComponent g (label j)).2
    let points (V : Over S) := (complexAlgebraicSpaceSchemeMap V (𝟙 (Space(V)))).hom
    let cmp (V : Over S) := IsHomeomorph.homeomorph (points V) (isHomeomorph_complexAlgebraicSpaceSchemeMap_id V)
    ∀ realizedAction : MulAction ℂˣ (An(Y.over)),
    letI := realizedAction
    ∀ continuousAction : ContinuousSMul ℂˣ (An(Y.over)),
    letI := continuousAction
    ∀ (action : ∀ (t : ℂˣ) (x : An(Y.over)), (cmp Y.over).symm (t • x) = t • (cmp Y.over).symm x)
      (fixed : ∀ (j : Fin 3) (t : ℂˣ) (x : An(F j)),
        t • (complexAlgebraicSpaceRealization.map ((Over.post AlgSpace.ofScheme).map (i j))) x =
          (complexAlgebraicSpaceRealization.map ((Over.post AlgSpace.ofScheme).map (i j))) x),
    ∀ (dim : Fin 3 → ℕ) (smooth : ∀ j, SmoothOfRelativeDimension (dim j) (F j).hom)
      (hausdorff : ∀ j, T2Space (An(F j))) (compact : ∀ j, CompactSpace (An(F j)))
      (finiteBetti : ∀ (j : Fin 3) (q : ℕ), Module.Finite ℚ (Cohomology ℚ (An(F j)) q : Type)),
    letI := smooth
    letI := hausdorff
    letI := compact
    letI := finiteBetti
    letI : ∀ j, ChartedSpace (Fin (dim j) → ℂ) (An(F j)) := fun j => (cmp (F j)).chartedSpace
    ∀ manifolds : ∀ j, IsManifold 𝓘(ℂ, Fin (dim j) → ℂ) ω (An(F j)),
    letI := manifolds
    letI : ∀ j, ChartedSpace (Fin (2 * dim j) → ℝ) (An(F j)) := fun j => complexChartRealCharts (dim j) (An(F j))
    let orient (j : Fin 3) := complexChartTauOrientationData (dim j) (An(F j))
    let native (j : Fin 3) {V : Over S} (h : F j = V) (c : LocH(F j)) :=
      letI : MulAction ℂˣ (ComplexPoint V) := Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint V))
      letI := trivialTorusAction_continuousSMul (ComplexPoint V)
      let f := (points (F j)).comp (Point.continuousMap (eqToHom h.symm))
      complexifyFixedBorelCoefficients (ComplexPoint V) (fun _ _ => rfl)
        ((ordinaryCohomologyPullback ℚ f).toLinearMap.baseChange A c)
    let Xf := seidelNormalFactorXUnit X.over I r hr hcodim g
    let Zn := seidelNormalFactorZNegUnit X.over I r hr hcodim g
    let Zp := seidelNormalFactorZPosUnit X.over I r hr hcodim g
    let Tf := seidelNormalFactorXtUnit X.over I r hr hcodim g
    let eulerSpec (e s : ∀ j, LocH(F j)) :=
      native 0 (seidelMasterComponent_scheme g .X) (e 0) = (Xf 0).val.val ∧
      native 1 (seidelMasterComponent_scheme g .Z) (e 1) = ((Zn 0) * (Zp 0)).val.val ∧
      native 2 (seidelMasterComponent_scheme g .Xt) (e 2) = (Tf 0).val.val ∧
      native 0 (seidelMasterComponent_scheme g .X) (s 0) = (if k = -1 then ((Xf 0 * Xf (-1))⁻¹).val.val else 1) ∧
      native 1 (seidelMasterComponent_scheme g .Z) (s 1) = (if k = -1 then ((Zn 0 * Zn (-1))⁻¹).val.val else ((Zp 0 * Zp (-1))⁻¹).val.val) ∧
      native 2 (seidelMasterComponent_scheme g .Xt) (s 2) = (if k = -1 then 1 else ((Tf 0 * Tf (-1))⁻¹).val.val)
    let res := masterBorelRestrictionHom X.over I g
    let atZero (c : ∀ j, LocH(F j)) (x : L[X, I]) :=
      native 0 (seidelMasterComponent_scheme g .X) (c 0) = (res x).1 ∧
      native 1 (seidelMasterComponent_scheme g .Z) (c 1) = (res x).2.1 ∧
      native 2 (seidelMasterComponent_scheme g .Xt) (c 2) = (res x).2.2
    let atInf (c : ∀ j, LocH(F j)) (y : L[X, I]) :=
      native 0 (seidelMasterComponent_scheme g .X) (c 0) =
        localizedBorelTranslate (ComplexPoint X.over) (fun _ _ => rfl) k
          (localizedBorelLoopFlip (ComplexPoint X.over) (res y).1) ∧
      native 1 (seidelMasterComponent_scheme g .Z) (c 1) =
        localizedBorelTranslate (ComplexPoint Zc[X.over, I]) (fun _ _ => rfl) k
          (localizedBorelLoopFlip (ComplexPoint Zc[X.over, I]) (res y).2.1) ∧
      native 2 (seidelMasterComponent_scheme g .Xt) (c 2) =
        localizedBorelTranslate (ComplexPoint Blc[X.over, I]) (fun _ _ => rfl) k
          (localizedBorelLoopFlip (ComplexPoint Blc[X.over, I]) (res y).2.2)
    let signF (j : Fin 3) : LocH(F j) →ₗ[A] LocH(F j) :=
        LinearMap.baseChange A (DirectSum.lmap (R := ℚ)
          (fun q : ℕ => ((-1 : ℚ) ^ q) • LinearMap.id (R := ℚ)
            (M := ((TopCat.of (An(F j))).singularCohomology
              (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) q : Type))))
    let J (n : ℕ) (x y : L[X, I]) : Fin 3 → A :=
      ![masterComponentIntegralX X
          ((localizedBorelLoopParity (ComplexPoint X.over))^[n] (res x).1 * (if k = -1 then ((Xf 0 * Xf (-1))⁻¹).val.val else 1) *
            localizedBorelTranslate (ComplexPoint X.over) (fun _ _ => rfl) k
              (localizedBorelLoopFlip (ComplexPoint X.over) (res y).1)),
        masterComponentIntegralZ X I
          ((localizedBorelLoopParity (ComplexPoint Zc[X.over, I]))^[n] (res x).2.1 * (if k = -1 then ((Zn 0 * Zn (-1))⁻¹).val.val else ((Zp 0 * Zp (-1))⁻¹).val.val) *
            localizedBorelTranslate (ComplexPoint Zc[X.over, I]) (fun _ _ => rfl) k
              (localizedBorelLoopFlip (ComplexPoint Zc[X.over, I]) (res y).2.1)),
        masterComponentIntegralXt X I
          ((localizedBorelLoopParity (ComplexPoint Blc[X.over, I]))^[n] (res x).2.2 * (if k = -1 then 1 else ((Tf 0 * Tf (-1))⁻¹).val.val) *
            localizedBorelTranslate (ComplexPoint Blc[X.over, I]) (fun _ _ => rfl) k
              (localizedBorelLoopFlip (ComplexPoint Blc[X.over, I]) (res y).2.2))]
    ∀ e s, eulerSpec e s →
    ∀ (u v : ∀ j, LocH(F j)) (x y : L[X, I]),
      atZero u x → atInf v y → ∀ (n : ℕ) (j : Fin 3),
      localizedFixedBorelIntegral (An(F j)) (2 * dim j) (orient j)
        ((signF j)^[n] (u j) * s j * v j) = J n x y j := by
  intro Y hT D label F i points cmp realizedAction continuousAction action fixed
    dim smooth hausdorff compact finiteBetti manifolds orient native Xf Zn Zp Tf
    eulerSpec res atZero atInf signF J e s hs u v x y hu hv n j
  letI : IsProjective X.over.hom := X.projective
  letI : IsProjective Zc[X.over, I].hom := by
    obtain ⟨pres⟩ := (inferInstance : IsProjective X.over.hom).nonempty_presentation
    have := pres.isClosedImmersion
    exact ⟨⟨{ ambientDimension := pres.ambientDimension
              immersion := I.subschemeι ≫ pres.immersion
              immersion_toBase := by rw [Category.assoc, pres.immersion_toBase]; rfl }⟩⟩
  letI : ∀ a, T2Space (An(F a)) := hausdorff
  letI : ∀ a, CompactSpace (An(F a)) := compact
  letI : ∀ a, SmoothOfRelativeDimension (dim a) (F a).hom := smooth
  letI : ∀ a, ChartedSpace (Fin (dim a) → ℂ) (An(F a)) := fun a => (cmp (F a)).chartedSpace
  letI : ∀ a, IsManifold 𝓘(ℂ, Fin (dim a) → ℂ) ω (An(F a)) := manifolds
  letI : ∀ a, ChartedSpace (Fin (2 * dim a) → ℝ) (An(F a)) := fun a => complexChartRealCharts (dim a) (An(F a))
  letI : IsProjective (Blc[X.over,I]).hom := by
    rw [← smoothCenterBlowupVariety_over X I r hr hcodim]
    exact (smoothCenterBlowupVariety X I r hr hcodim).projective
  letI : Nonempty I.blowUp := by
    change Nonempty (Blc[X.over,I]).left
    rw [← smoothCenterBlowupVariety_over X I r hr hcodim]
    letI := (smoothCenterBlowupVariety X I r hr hcodim).isIntegral
    infer_instance
  have transport (a : Fin 3) (V : Over S) (h : F a = V)
      [IsProjective V.hom] [SmoothOfRelativeDimension (dim a) V.hom] :
      letI : MulAction ℂˣ (ComplexPoint V) :=
        Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint V))
      letI := trivialTorusAction_continuousSMul (ComplexPoint V)
      letI := complexChartRealCharts (dim a) (ComplexPoint V)
      localizedFixedBorelIntegral (An(F a)) (2 * dim a) (orient a)
        ((signF a)^[n] (u a) * s a * v a) =
      localizedComplexBorelIntegral (ComplexPoint V) (2 * dim a)
        (complexChartTauOrientationData (dim a) (ComplexPoint V)) (fun _ _ => rfl)
        ((localizedBorelLoopParity (ComplexPoint V))^[n] (native a h (u a)) *
          native a h (s a) * native a h (v a)) := by
    subst V
    letI := hausdorff a
    letI := compact a
    letI : MulAction ℂˣ (ComplexPoint (F a)) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint (F a)))
    letI := trivialTorusAction_continuousSMul (ComplexPoint (F a))
    have hmap : (points (F a)).comp (Point.continuousMap (eqToHom (rfl : F a = F a).symm)) =
        (cmp (F a)).toContinuousMap := by
      apply ContinuousMap.ext
      intro z
      change points (F a) (Point.map (𝟙 (F a)) z) = points (F a) z
      rw [Point.map_id]
    unfold native
    rw [hmap]
    exact @seidelNativePairing_pullback (dim a) (ComplexPoint (F a)) (An(F a))
      _ _ _ _ _ _ _ _ _ _ (fun _ _ => rfl) (cmp (F a)) (manifolds a) n (u a) (s a) (v a)
  fin_cases j
  · have h : F 0 = X.over := seidelMasterComponent_scheme g .X
    letI : SmoothOfRelativeDimension (dim 0) (X.over).hom := by
      rw [← h]
      exact smooth 0
    have heq := transport 0 (X.over) h
    rw [hu.1, hs.2.2.2.1, hv.1] at heq
    unfold J
    simp only [masterComponentIntegralX_eq_localized X (dim 0)]
    exact heq
  · have h : F 1 = Zc[X.over,I] := seidelMasterComponent_scheme g .Z
    letI : SmoothOfRelativeDimension (dim 1) (Zc[X.over,I]).hom := by
      rw [← h]
      exact smooth 1
    have heq := transport 1 (Zc[X.over,I]) h
    rw [hu.2.1, hs.2.2.2.2.1, hv.2.1] at heq
    unfold J
    simp only [masterComponentIntegralZ_eq_localized X I (dim 1)]
    exact heq
  · have h : F 2 = Blc[X.over,I] := seidelMasterComponent_scheme g .Xt
    letI : SmoothOfRelativeDimension (dim 2) (Blc[X.over,I]).hom := by
      rw [← h]
      exact smooth 2
    have heq := transport 2 (Blc[X.over,I]) h
    rw [hu.2.2, hs.2.2.2.2.2, hv.2.2] at heq
    unfold J
    simp only [masterComponentIntegralXt_eq_localized X I (dim 2)]
    exact heq

end HodgeAtoms

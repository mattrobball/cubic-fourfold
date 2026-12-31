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

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.seidel_pairing_localization_formula.euler_spec
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.blowup_hs_isomorphism.pullback_hodge_morphism.analytic_blowup_map.blowup_projectivity
import HodgeConjecture.Lemmas.AlgebraicTopology.Singular.Cohomology
import Hironaka.Scheme.BlowUpSequence.SmoothCenter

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
set_option autoImplicit false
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


/-- Given two localized master loops, their native restrictions at zero and the translated reversed restrictions at infinity admit lifts to rational Betti coordinates with localized coefficients on the three fixed components. -/
theorem seidelOrderedNative_lift
    (k : ℤ) :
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
    let E := seidelVarietyOf k Y (masterTarget_action_coordinates g)
    let β := masterCocharacterClass X I r hr hcodim g (-k)
    let N := oneCycleGroup X.scheme ⧸ (⨅ L : InvertibleSheaf X.scheme, (oneCyclePairing X.structureMap L).ker)
    let C := MasterCurveCoordinate N
    let coord (d : D) : C := (MasterCurveCoordinate.finAddEquiv N).symm
      (masterEffectiveOrdinaryCoordinate X I r hr hcodim g d).val
    let δ (j : Fin 3) : C := MasterCurveCoordinate.mk 0 0 0 (-k) + masterSectionClass (label j) k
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
    ∀ x y : L[X, I], ∃ c d : ∀ j, LocH(F j), atZero c x ∧ atInf d y := by
  intro Y hT D label F i E β N C coord δ points cmp act cont action fixed dim smooth haus compact
    betti manifolds orient native Xf Zn Zp Tf eulerSpec res atZero atInf x y
  classical
  obtain ⟨pres⟩ := (inferInstance : IsProjective X.structureMap).nonempty_presentation
  have hPimm := pres.isClosedImmersion
  let PZ : ProjectiveSpace.Presentation (I.subschemeι ≫ X.over.hom) := {
    ambientDimension := pres.ambientDimension
    immersion := I.subschemeι ≫ pres.immersion
    immersion_toBase := by
      show (I.subschemeι ≫ pres.immersion) ≫
        ProjectiveSpace.toBase (Fin (pres.ambientDimension + 1)) (Spec ↧ℂ) =
        I.subschemeι ≫ X.structureMap
      rw [Category.assoc, pres.immersion_toBase] }
  have : IsProjective (Over.mk (I.blowUpπ ≫ X.over.hom)).hom :=
    (blowup_projectivity (X := X.over) I).2
  have : IsProjective (Over.mk (I.subschemeι ≫ X.over.hom)).hom := ⟨⟨PZ⟩⟩
  have : Smooth (Over.mk (I.subschemeι ≫ X.over.hom)).hom :=
    ‹Smooth (I.subschemeι ≫ X.over.hom)›
  have : SmoothOfRelativeDimension (TopologicalSpace.dim X.scheme) X.over.hom :=
    AlgebraicGeometry.SmoothOfRelativeDimension.of_isIntegral X.over.hom
  have hBl : SmoothOfRelativeDimension (TopologicalSpace.dim X.scheme)
      (Over.mk (I.blowUpπ ≫ X.over.hom)).hom :=
    smoothOfRelativeDimension_blowUpπ_comp_of_smooth X.over.hom (TopologicalSpace.dim X.scheme) I
  have : Smooth (Over.mk (I.blowUpπ ≫ X.over.hom)).hom :=
    SmoothOfRelativeDimension.smooth (TopologicalSpace.dim X.scheme) _
  have hfinCP : ∀ (V : Over S) [IsProper V.hom] [IsProjective V.hom] [Smooth V.hom] (q : ℕ),
      Module.Finite ℚ
        (AlgebraicTopology.Singular.Cohomology ℚ (TopCat.of (ComplexPoint V)) q : Type) := by
    intro V hP hP2 hSm q
    have hfin' := finiteDimensional_singularHomology_smoothProjectiveComplexPoint_rawQ V q
    have hfinQ : Module.Finite ℚ (Homology ℚ (TopCat.of (ComplexPoint V)) q) := hfin'
    have := hfinQ
    have := (Module.finite_dual_iff (K := ℚ)
      (V := Homology ℚ (TopCat.of (ComplexPoint V)) q)).mpr hfinQ
    exact Module.Finite.equiv
      (cohomologyEquivDualHomology ℚ (TopCat.of (ComplexPoint V)) q).symm
  let : MulAction ℂˣ (ComplexPoint X.over) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint X.over))
  let := trivialTorusAction_continuousSMul (ComplexPoint X.over)
  let : MulAction ℂˣ (ComplexPoint (Over.mk (I.subschemeι ≫ X.over.hom))) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint (Over.mk (I.subschemeι ≫ X.over.hom))))
  let := trivialTorusAction_continuousSMul (ComplexPoint (Over.mk (I.subschemeι ≫ X.over.hom)))
  let : MulAction ℂˣ (ComplexPoint (Over.mk (I.blowUpπ ≫ X.over.hom))) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint (Over.mk (I.blowUpπ ≫ X.over.hom))))
  let := trivialTorusAction_continuousSMul (ComplexPoint (Over.mk (I.blowUpπ ≫ X.over.hom)))
  have hsurjX := nativeMap_surjective ((seidelMasterComponent g MasterFixedComponent.X).1)
    X.over (seidelMasterComponent_scheme g .X) (fun _ _ => rfl) (hfinCP X.over)
  have hsurjZ := nativeMap_surjective ((seidelMasterComponent g MasterFixedComponent.Z).1)
    (Over.mk (I.subschemeι ≫ X.over.hom)) (seidelMasterComponent_scheme g .Z)
    (fun _ _ => rfl) (hfinCP (Over.mk (I.subschemeι ≫ X.over.hom)))
  have hsurjXt := nativeMap_surjective ((seidelMasterComponent g MasterFixedComponent.Xt).1)
    (Over.mk (I.blowUpπ ≫ X.over.hom)) (seidelMasterComponent_scheme g .Xt)
    (fun _ _ => rfl) (hfinCP (Over.mk (I.blowUpπ ≫ X.over.hom)))
  obtain ⟨e0, he0⟩ := hsurjX (res x).1
  obtain ⟨e1, he1⟩ := hsurjZ (res x).2.1
  obtain ⟨e2, he2⟩ := hsurjXt (res x).2.2
  obtain ⟨s0, hs0⟩ := hsurjX (localizedBorelTranslate (ComplexPoint X.over) (fun _ _ => rfl) k
    (localizedBorelLoopFlip (ComplexPoint X.over) (res y).1))
  obtain ⟨s1, hs1⟩ := hsurjZ (localizedBorelTranslate (ComplexPoint Zc[X.over, I]) (fun _ _ => rfl) k
    (localizedBorelLoopFlip (ComplexPoint Zc[X.over, I]) (res y).2.1))
  obtain ⟨s2, hs2⟩ := hsurjXt (localizedBorelTranslate (ComplexPoint Blc[X.over, I]) (fun _ _ => rfl) k
    (localizedBorelLoopFlip (ComplexPoint Blc[X.over, I]) (res y).2.2))
  exact ⟨fun j => match j with | 0 => e0 | 1 => e1 | 2 => e2,
    fun j => match j with | 0 => s0 | 1 => s1 | 2 => s2,
    ⟨he0, he1, he2⟩, ⟨hs0, hs1, hs2⟩⟩

end HodgeAtoms

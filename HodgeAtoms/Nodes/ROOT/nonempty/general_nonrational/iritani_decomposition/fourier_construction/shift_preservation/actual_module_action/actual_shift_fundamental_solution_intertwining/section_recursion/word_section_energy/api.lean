module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.word_section
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.word_section
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.word_section.api
import all HodgeAtoms.Nodes.«def».iritani.seidel_space.variety_public.IsSectionClass
import all HodgeAtoms.Nodes.«def».iritani.seidel_space.variety_public.seidelVariety_fibre_zero.api
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.variety_public.seidelVariety_fibre_zero.chart_etale
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.variety_public.seidelVariety_nonempty_helpers.seidel_points
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.variety_public.seidelVariety_nonempty_helpers.seidel_chart
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.variety_public.seidelVariety_nonempty_helpers.seidel_quotient
import HodgeAtoms.Nodes.«def».iritani.seidel_space.variety_public.puncturedPlane
import StacksFrontier.AlgebraicGeometry.RelativeProjSeparated.Basic
import StacksFrontier.AlgebraicGeometry.Descent.EtaleLocal.Fiber

public noncomputable section

open AlgebraicGeometry AlgebraicGeometry.ComplexPoint AlgebraicTopology.Singular CategoryTheory CategoryTheory.Limits TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces HodgeAtoms.Stack MonoidalCategory CartesianMonoidalCategory
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
open scoped MonObj AlgebraicGeometry Polynomial Manifold ContDiff BigOperators Classical
open HodgeAtoms.SeidelVarietyHelpers

namespace HodgeAtoms

set_option quotPrecheck false
set_option cleanup.letToHave false
set_option autoImplicit false
local notation "S" => Spec (CommRingCat.of ℂ)
local notation "Sℂ" => Spec (CommRingCat.of ℂ)
local notation "A1Over" => Over.mk (Spec.map (CommRingCat.ofHom (algebraMap ℂ ℂ[X])))
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "T₁" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))
local notation "P" => MvPolynomial Bool ℂ
local notation "A" => HomogeneousParameterLocalization ℂ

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
local notation "Zc[" X "," I "]" => Over.mk ((I).subschemeι ≫ (X).hom)
local notation "Blc[" X "," I "]" => Over.mk ((I).blowUpπ ≫ (X).hom)
local notation "κ[" q "]" =>
  (MasterCurveCoordinate.finAddEquiv N₁[X.over]).symm
    (masterEffectiveOrdinaryCoordinate X I r hr hcodim g q).val


/-- A nonzero word section invariant is witnessed by a section class on the Seidel
variety in the given coordinates. -/
@[blueprint "HodgeAtoms.seidelWordSection_exists_isSectionClass"]
theorem seidelWordSection_exists_isSectionClass (k : ℤ) :
    letI := masterTargetModObj g
    letI := masterTargetMulAction g
    letI := masterTarget_continuousSMul g
    ∀ (d : MasterCurveCoordinate N₁[X.over]) (a b : BorelCohomologyRing F[X, I] ℂ)
      (w : List (BorelCohomologyRing F[X, I] ℂ)),
      seidelWordSection X I r hr hcodim g k d a w b ≠ 0 →
      ∃ ε : effectiveNumericalCurveClasses
          (seidelVarietyOf k W[X, I] (masterTarget_action_coordinates g)).variety.structureMap,
        (seidelVarietyOf k W[X, I] (masterTarget_action_coordinates g)).IsSectionClass ε
          ((masterCurveCoordinates X.over I r hr hcodim g).symm d) := by
  letI := masterTargetModObj g
  letI := masterTargetMulAction g
  letI := masterTarget_continuousSMul g
  intro d a b w hne
  by_contra hcon
  simp only [not_exists] at hcon
  apply hne
  rw [seidelWordSection_eq]
  show (seidelVarietyOf k W[X, I] (masterTarget_action_coordinates g)).sectionCorrelator
    ((masterCurveCoordinates X.over I r hr hcodim g).symm d) _ = 0
  unfold SeidelVariety.sectionCorrelator
  exact finsum_eq_zero_of_forall_eq_zero fun ε => if_neg (hcon ε)

/-- The zero-fibre section of a Seidel variety is locally quasi-finite: it is the composite
of a closed immersion into the zero chart with the étale chart section. -/
@[blueprint "HodgeAtoms.fibreZeroSection_locallyQuasiFinite"]
theorem fibreZeroSection_locallyQuasiFinite {k : ℤ} {Y : SmoothProjectiveComplexVariety}
    [ModObj (T₁).X Y.over] [MulAction ℂˣ (ComplexPoint Y.over)]
    [ContinuousSMul ℂˣ (ComplexPoint Y.over)]
    (E : SeidelVariety k Y) {e0 : _}
    (het : Etale (HodgeAtoms.SeidelVarietyHelpers.chartZeroSection E e0).left) :
    LocallyQuasiFinite (HodgeAtoms.SeidelVarietyHelpers.fibreZeroSection E e0).left := by
  haveI := het
  haveI : IsClosedImmersion (lift (toUnit Y.over ≫ a1Pt 0) (𝟙 Y.over)).left := by
    haveI : IsSeparated (CategoryTheory.CartesianMonoidalCategory.snd A1Over Y.over).left := by
      haveI : IsSeparated (A1Over).hom := by
        show IsSeparated (Spec.map (CommRingCat.ofHom (algebraMap ℂ ℂ[X])))
        infer_instance
      show IsSeparated (Limits.pullback.snd (A1Over).hom Y.over.hom)
      infer_instance
    apply Stacks.AlgebraicGeometry.RelativeProjSeparated.isClosedImmersion_of_section
      (CategoryTheory.CartesianMonoidalCategory.snd A1Over Y.over).left
    rw [← Over.comp_left, lift_snd, Over.id_left]
  haveI : LocallyQuasiFinite (lift (toUnit Y.over ≫ a1Pt 0) (𝟙 Y.over)).left :=
    inferInstance
  haveI : LocallyQuasiFinite (HodgeAtoms.SeidelVarietyHelpers.chartZeroSection E e0).left :=
    Stacks.AlgebraicGeometry.LocallyQuasiFinite.of_etale _
  unfold HodgeAtoms.SeidelVarietyHelpers.fibreZeroSection
  rw [Over.comp_left]
  infer_instance

end HodgeAtoms

module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.forward_section_comparison


public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.seidel_master_component
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.represented_stable_map_homology_classes

public import HodgeAtoms.Nodes.«def».iritani.seidel_space.variety_public.IsSectionClass
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.seidel_spine_coordinates.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.seidel_spine_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.seidel_fixed_spine_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.seidel_spine_pairing
public noncomputable section
open AlgebraicTopology.Singular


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
local notation "D[" X ", " I "]" => effectiveNumericalCurveClasses (W[X, I]).structureMap
local notation "N₁[" X "]" => oneCycleGroup (X).left ⧸
  (⨅ L : InvertibleSheaf (X).left, (oneCyclePairing (X).hom L).ker)

local notation "Pt" => Spec (CommRingCat.of ℂ)


local notation "pt₀" => Over.mk (𝟙 Pt)
local notation "H₂[" Y "]" => IntegralSingularHomology 2 (ComplexPoint (Y).over)
local notation "evAt[" Y ", " f ", " j "]" =>
  (f).toStableMap.obj.of.obj.ev (j) ≫ Limits.pullback.fst (Y).structureMap (𝟙 Pt)
attribute [local instance high] SubMulAction.mulAction

/-- For the master degeneration of a smooth projective complex variety with smooth integral center of codimension at least two, either unit weight k, and a complex point of a fixed component other than whole, there is a two-marked genus-zero stable map to the Seidel variety evaluating to that point in the zero and infinity fibres respectively. Its homology class projects to the fundamental class of the line and for some weight-k homogeneous lift has Borel image in the generated subgroup with numerical class given by the inverse coordinates of masterSectionClass of that component at k. -/
@[blueprint "HodgeAtoms.seidelMarkedSpine"]
theorem seidelMarkedSpine (k : ℤ) (hk : k = -1 ∨ k = 1)
    (F : MasterFixedComponent) (hn : F ≠ .whole)
    (x : pt₀ ⟶ (seidelMasterComponent g F).1) :
    letI := masterTargetModObj g
    letI := masterTargetMulAction g
    letI := masterTarget_continuousSMul g
    let Y := W[X, I]
    let E := seidelVarietyOf k W[X, I] (masterTarget_action_coordinates g)
    letI : LocallyOfFiniteType (pt₀).hom := inferInstanceAs (LocallyOfFiniteType (𝟙 Pt))
    let w : ComplexPoint Y.over := x ≫ (seidelMasterComponent g F).2
    let z : EquivariantNumericalCurveGroup (W[X, I]).over :=
      (masterCurveCoordinates X.over I r hr hcodim g).symm (masterSectionClass F k)
  let P := Over.mk (ProjectiveSpace.toBase (Fin 2) Pt)
  letI : SmoothOfRelativeDimension 1 P.hom := projective_space_smooth_relative_dimension 1
  letI : IsProjective P.hom :=
    ⟨⟨{ ambientDimension := 1
        immersion := 𝟙 P.left
        immersion_toBase := Category.id_comp _ }⟩⟩
  letI : ConnectedSpace P.left := projective_line_connected
  let π : C(ComplexPoint E.variety.over, ComplexPoint P) :=
    (⟨ComplexProjectiveSpace.projectivizationToComplexPoint (n := 1),
      ComplexProjectiveSpace.continuous_projectivizationToComplexPoint⟩ :
      C(_, ComplexPoint P)).comp
        ((seidelProjection k (ComplexPoint Y.over)).comp E.points.symm.toContinuousMap)
  ∃ (s : H₂[E.variety]) (f : Stack.GenusZeroStableMap E.variety.over 2 s pt₀),
    evAt[E.variety,f,0] = (E.points (seidelFibreZero k (ComplexPoint Y.over) w)).left ∧
    evAt[E.variety,f,1] = (E.points (seidelFibreInfinity k (ComplexPoint Y.over) w)).left ∧
    ∃ (φ : C(SeidelVector, (Units.nonZeroSubMul ℂ (Fin (2 + 1) → ℂ) : Type)))
      (hφ : ∀ (s : ℂˣ) (v : SeidelVector), (φ (s • v)).val = ((s ^ k : ℂˣ) : ℂ) • (φ v).val),
      homologyMap ℤ 2 (TopCat.ofHom π) (IntegralKronecker.homologyComparison _ 2 s) =
        (Classical.choose (integral_complex_fundamental_class 1 P) :
          Homology ℤ (TopCat.of (ComplexPoint P)) 2) ∧
      ∃ hc : homologyMap ℤ 2 (E.toBorel φ hφ) (IntegralKronecker.homologyComparison _ 2 s) ∈
          borelGeneratedCurveSubgroup Y.over,
        (QuotientAddGroup.mk ⟨_, hc⟩ : EquivariantNumericalCurveGroup Y.over) = z := by
  let := masterTargetModObj g
  let := masterTargetMulAction g
  let := masterTarget_continuousSMul g
  let Y := W[X, I]
  let E := seidelVarietyOf k Y (masterTarget_action_coordinates g)
  let w : ComplexPoint Y.over := x ≫ (seidelMasterComponent g F).2
  have hw : ∀ t : ℂˣ, t • w = w := fun t =>
    (seidelMasterComponent_properties g F hn).2 pt₀ x (ClosedPointAction.pointsEquiv.symm t)
  obtain ⟨s, hs⟩ := seidelFixedSpineMap E w hw
  obtain ⟨φ, hφ, b, hb, hd⟩ := seidelSpineBase k hk
  obtain ⟨f, h₀, h₁, hπ, hB⟩ := seidelSpineComparison E w hw s hs φ hφ b hb
  refine ⟨_, f, h₀, h₁, φ, hφ, hπ, ?_⟩
  obtain ⟨hc, hclass⟩ := seidelSpineCoordinates X.over I r hr hcodim g k hk F hn x _
    (seidelSpinePairing k b hd) hw
  rw [hB]
  exact ⟨hc, (masterCurveCoordinates X.over I r hr hcodim g).eq_symm_apply.mpr hclass⟩

end HodgeAtoms

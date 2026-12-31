module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.variety_public.IsSectionClass
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.variety_public.seidelVariety_nonempty
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.center_maps.finite_pushforward_fibers.numerical_inclusion_pushforward
public import HodgeAtoms.Nodes.«def».iritani.master_effective_ordinary_coordinate
public import HodgeAtoms.Nodes.«def».iritani.master_equivariant_target_public.masterTargetMulAction

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_parameter_theorem.integral_to_numerical_curve_class
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.topological_duality.analytic_manifold_orientation_fundamental_class
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.curve_degree_generator
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_parameter_theorem.projective_effective_curve_homology.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.seidel_fixed_pointwise.projection
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.integral_homology_and_kronecker_pairing

public noncomputable section

open AlgebraicGeometry AlgebraicTopology.Singular CategoryTheory TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces HodgeAtoms.Stack MonoidalCategory CartesianMonoidalCategory
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.center_maps.finite_pushforward_fibers
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group
open scoped MonObj TensorProduct Manifold ContDiff BigOperators Classical

namespace HodgeAtoms

set_option quotPrecheck false
set_option cleanup.letToHave false
set_option autoImplicit false
local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "T₁" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))
local notation "T₂" => TauCeti.SplitTorus.groupScheme ℂ (ULift Bool)
local notation "P" => MvPolynomial Bool ℂ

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

/-- The projection of an effective algebraic homology class on the Seidel bundle is a nonnegative integral multiple of the oriented fundamental class of the projective line. -/
theorem seidelProjectionEffectiveDegree (k : ℤ) :
    letI := masterTargetModObj g
    letI := masterTargetMulAction g
    letI := masterTarget_continuousSMul g
    let E := seidelVarietyOf k W[X, I] (masterTarget_action_coordinates g)
    let P₁ : Over S := Over.mk (ProjectiveSpace.toBase (Fin 2) S)
    letI : SmoothOfRelativeDimension 1 P₁.hom := projective_space_smooth_relative_dimension 1
    letI : IsProjective P₁.hom :=
      ⟨⟨{ ambientDimension := 1
          immersion := 𝟙 P₁.left
          immersion_toBase := Category.id_comp _ }⟩⟩
    letI : ConnectedSpace P₁.left := projective_line_connected
    let πmap : C(ComplexPoint E.variety.over, ComplexPoint P₁) :=
      (⟨ComplexProjectiveSpace.projectivizationToComplexPoint (n := 1),
        ComplexProjectiveSpace.continuous_projectivizationToComplexPoint⟩ :
        C(_, ComplexPoint P₁)).comp
          ((seidelProjection k F[X, I]).comp E.points.symm.toContinuousMap)
    let fundP : AlgebraicTopology.Singular.Homology ℤ (TopCat.of (ComplexPoint P₁)) 2 :=
      Classical.choose (integral_complex_fundamental_class 1 P₁)
    ∀ β : ↥(projectiveEffectiveCurveHomology E.variety.over),
      ∃ m : ℕ, homologyMap ℤ 2 (TopCat.ofHom πmap)
        (IntegralKronecker.homologyComparison _ 2 β.val) = (m : ℤ) • fundP := by
  classical
  intro E P₁ πmap fundP β
  letI := masterTargetModObj g
  letI := masterTargetMulAction g
  letI := masterTarget_continuousSMul g
  letI : SmoothOfRelativeDimension 1 P₁.hom := projective_space_smooth_relative_dimension 1
  letI : IsProjective P₁.hom :=
    ⟨⟨{ ambientDimension := 1
        immersion := 𝟙 P₁.left
        immersion_toBase := Category.id_comp _ }⟩⟩
  letI : ConnectedSpace P₁.left := projective_line_connected
  have hβ : β.val ∈ AddSubmonoid.closure
      {β' | IsOrientedProjectiveCurveImage E.variety.over β'} := by
    rw [← projectiveEffectiveCurveHomology_def]
    exact β.2
  refine AddSubmonoid.closure_induction (motive := fun x _ =>
    ∃ m : ℕ, homologyMap ℤ 2 (TopCat.ofHom πmap)
      (IntegralKronecker.homologyComparison _ 2 x) = (m : ℤ) • fundP) ?_ ?_ ?_ hβ
  · intro x hx
    obtain ⟨C, hconn, hsmooth, hproj, f, c, hc, rfl⟩ :=
      isOrientedProjectiveCurveImage_iff.mp hx
    letI := hconn
    letI := hsmooth
    letI := hproj
    obtain ⟨d, hd⟩ := seidelAlgebraicProjection E
    have hπ : complexAnalytification.map d = TopCat.ofHom πmap := by
      apply TopCat.ext
      exact hd
    have hfundP : ∀ (y : ComplexPoint P₁)
        (φ : OpenPartialHomeomorph (ComplexPoint P₁) (Fin 1 → ℂ)),
        φ ∈ IsManifold.maximalAtlas 𝓘(ℂ, Fin 1 → ℂ) ω (ComplexPoint P₁) →
        ∀ hy : y ∈ φ.source,
          (relativeHomologyProjection ℤ (pointComplementPair y) 2).hom fundP =
            chartLocalClass 1 φ y hy :=
      (Classical.choose_spec (integral_complex_fundamental_class 1 P₁)).1
    obtain ⟨m, hm⟩ := projectiveCurveMap_homologyMap_eq_natCast_smul (f ≫ d) c hc fundP hfundP
    refine ⟨m, ?_⟩
    rw [IntegralKronecker.homologyComparison_naturality, AddEquiv.apply_symm_apply]
    have hmapf : complexAnalytification.map f =
        TopCat.ofHom (Point.continuousMap f) := by
      apply TopCat.ext
      intro z
      rfl
    rw [← hmapf, ← hπ]
    change (homologyMap ℤ 2 (complexAnalytification.map d)).comp
      (homologyMap ℤ 2 (complexAnalytification.map f)) c = (m : ℤ) • fundP
    rw [← homologyMap_comp, ← Functor.map_comp]
    exact hm
  · exact ⟨0, by simp⟩
  · intro x y _ _ ihx ihy
    obtain ⟨m, hm⟩ := ihx
    obtain ⟨n, hn⟩ := ihy
    refine ⟨m + n, ?_⟩
    rw [map_add, map_add, hm, hn, Nat.cast_add]
    exact (add_zsmul fundP (m : ℤ) (n : ℤ)).symm

end HodgeAtoms

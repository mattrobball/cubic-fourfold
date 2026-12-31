module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_equivariant_target_public.masterTarget_continuousSMul
public import HodgeAtoms.Nodes.«def».iritani.master_equivariant_numerical_group_public.borelGeneratedCurveSubgroup
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.variety_public.toBorel
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.Projective
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.homological_degree_substack.degree_of_map_to_line
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.stable_map_point_normalized_component_sums
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.seidel_fixed_pointwise.borel_factor.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_public.borelApproximationMap
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.projective_line_is_curve
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.integral_homology_and_kronecker_pairing_public.integralHomologyMap.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.integral_homology_and_kronecker_pairing
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.seidel_fixed_pointwise.dichotomy
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.seidel_fixed_pointwise.projection
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.stable_map_homology_class.api

public section

open AlgebraicGeometry CategoryTheory AlgebraicGeometry.ComplexProjectiveSpace
open AlgebraicTopology.Singular TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open scoped MonObj

namespace HodgeAtoms

attribute [local instance high] SubMulAction.mulAction
local notation "S" => Spec (CommRingCat.of ℂ)
local notation "P₁" => Over.mk (ProjectiveSpace.toBase (Fin 2) S)

/-- Relative to any class of base degree one, each rational curve contributes
a nonnegative integral multiple to the projected Borel class. -/
theorem seidelProjectedRationalMultiple {k : ℤ} {Y : SmoothProjectiveComplexVariety}
    [MulAction ℂˣ (ComplexPoint Y.over)] (E : SeidelVariety k Y)
    (φ : C(SeidelVector, (Units.nonZeroSubMul ℂ (Fin (2 + 1) → ℂ) : Type)))
    (hφ : ∀ (s : ℂˣ) (v : SeidelVector), (φ (s • v)).val = ((s ^ k : ℂˣ) : ℂ) • (φ v).val)
    (f : P₁ ⟶ E.variety.over)
    (z : Homology ℤ (TopCat.of (ComplexPoint E.variety.over)) 2) :
    letI : MulAction ℂˣ PUnit.{1} := PUnit.mulAction
    let P := Over.mk (ProjectiveSpace.toBase (Fin 2) S)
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
    homologyMap ℤ 2 (TopCat.ofHom π) z =
      Classical.choose (integral_complex_fundamental_class 1 P) →
    let c := stableMapHomologyClass E.variety.over Unit (fun _ => Point.continuousMap f)
    let p := borelApproximationMap (ContinuousMap.const (ComplexPoint Y.over) PUnit.unit)
      (fun _ _ => Subsingleton.elim _ _) 2
    ∃ n : ℕ, homologyMap ℤ 2 p
      (homologyMap ℤ 2 (E.toBorel φ hφ) (IntegralKronecker.homologyComparison _ 2 c)) =
      n • homologyMap ℤ 2 p (homologyMap ℤ 2 (E.toBorel φ hφ) z) := by
  letI : MulAction ℂˣ PUnit.{1} := PUnit.mulAction
  letI : SmoothOfRelativeDimension 1 (P₁).hom := projective_space_smooth_relative_dimension 1
  letI : IsProjective (P₁).hom :=
    ⟨⟨{ ambientDimension := 1
        immersion := 𝟙 (P₁).left
        immersion_toBase := Category.id_comp _ }⟩⟩
  letI : ConnectedSpace (P₁).left := projective_line_connected
  intro P π hz c p
  obtain ⟨a,ha⟩ := seidelAlgebraicProjection E
  obtain ⟨b,hb⟩ := seidelBorelProjectionFactor E a ha φ hφ
  have hπ : complexAnalytification.map a = TopCat.ofHom π := by
    apply TopCat.ext
    exact ha
  letI : (P₁).left.Over S := ⟨(P₁).hom⟩
  letI : (P₁).left.IsCurveOver ℂ := projectiveLine_isCurveOver
  let d := InvertibleSheaf.eulerDegree ℂ
    ((InvertibleSheaf.pullback (f.left ≫ a.left)).obj projectiveLineO1)
  have hd : 0 ≤ d := by
    rcases projectiveLineDegreeDichotomy P₁ (f ≫ a) projectiveLine_isCurveOver with h | h
    · exact h.1.ge
    · exact h.1.le
  have h := projectiveLine_sum_integralHomologyMap_eq_sum_eulerDegree_smul
    (fun _ : Unit => f) a
  have hs := congrArg (IntegralKronecker.homologyComparison (complexAnalytification.obj P₁) 2) h
  rw [IntegralKronecker.homologyComparison_naturality, map_zsmul,
    AddEquiv.apply_symm_apply, Fintype.sum_unique] at hs
  simp only [IntegralKronecker.integralHomologyMap_def, Fintype.sum_unique] at hs
  let w := IntegralKronecker.homologyComparison (TopCat.of (ComplexPoint E.variety.over)) 2 c
  have hw : homologyMap ℤ 2 (complexAnalytification.map a) w =
      d • homologyMap ℤ 2 (complexAnalytification.map a) z := by
    erw [hπ,hz,← hπ]
    obtain ⟨u,hu,hu'⟩ := stableMapHomologyClass_exists_fundamental E.variety.over Unit
      (fun _ => Point.continuousMap f)
    have he : u = Classical.choose (integral_complex_fundamental_class 1 P₁) :=
      (integral_complex_fundamental_class 1 P₁).unique hu
        (Classical.choose_spec (integral_complex_fundamental_class 1 P₁)).1
    dsimp only [w,c]
    rw [hu', Fintype.sum_unique, he]
    exact hs
  refine ⟨d.toNat,?_⟩
  change (homologyMap ℤ 2 p).comp (homologyMap ℤ 2 (E.toBorel φ hφ)) w =
    d.toNat • (homologyMap ℤ 2 p).comp (homologyMap ℤ 2 (E.toBorel φ hφ)) z
  erw [← homologyMap_comp, hb, homologyMap_comp, LinearMap.comp_apply, hw, map_zsmul,
    LinearMap.comp_apply, ← natCast_zsmul, Int.toNat_of_nonneg hd]

end HodgeAtoms

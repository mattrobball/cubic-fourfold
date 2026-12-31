module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.homological_degree_substack.degree_of_map_to_line
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.stable_map_point_normalized_component_sums
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing_public.oneCyclePairing
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.curve_image_cycle_pairing
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.projective_line_is_curve
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.integral_homology_and_kronecker_pairing_public.integralHomologyMap.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.integral_homology_and_kronecker_pairing
import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.contracted_stable_map
import TauCeti.AlgebraicGeometry.Noetherian
import TauCeti.AlgebraicGeometry.IntersectionNumber.Nef.Pullback

public section

open AlgebraicGeometry CategoryTheory AlgebraicTopology.Singular
open TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing

namespace HodgeAtoms

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "P₁" => Over.mk (ProjectiveSpace.toBase (Fin 2) S)

/-- After any projection to the projective line the integral class of
a stable map is the degree of the projected image cycle times the
complex fundamental class. -/
theorem projectedImageCycle_homology (Y : Over S) [IsProper Y.hom] (π : Y ⟶ P₁)
    {n : ℕ} {c : IntegralSingularHomology 2 (ComplexPoint Y)} :
    letI : LocallyOfFiniteType (Over.mk (𝟙 S)).hom := inferInstanceAs (LocallyOfFiniteType (𝟙 S))
    letI : SmoothOfRelativeDimension 1 (P₁).hom := projective_space_smooth_relative_dimension 1
    letI : IsProjective (P₁).hom :=
      ⟨⟨{ ambientDimension := 1
          immersion := 𝟙 (P₁).left
          immersion_toBase := Category.id_comp _ }⟩⟩
    letI : ConnectedSpace (P₁).left := projective_line_connected
    ∀ F : Stack.GenusZeroStableMap Y n c (Over.mk (𝟙 S)),
      let d := oneCyclePairing Y.hom ((InvertibleSheaf.pullback π.left).obj projectiveLineO1)
          (markedMapPointImageCycle Y.hom F.toStableMap.obj)
      0 ≤ d ∧ homologyMap ℤ 2 (complexAnalytification.map π)
          (IntegralKronecker.homologyComparison _ 2 c) = d •
          (Classical.choose (integral_complex_fundamental_class 1 P₁) :
            Homology ℤ (TopCat.of (ComplexPoint P₁)) 2) := by
  letI : LocallyOfFiniteType (Over.mk (𝟙 S)).hom := inferInstanceAs (LocallyOfFiniteType (𝟙 S))
  letI : SmoothOfRelativeDimension 1 (P₁).hom := projective_space_smooth_relative_dimension 1
  letI : IsProjective (P₁).hom :=
    ⟨⟨{ ambientDimension := 1
        immersion := 𝟙 (P₁).left
        immersion_toBase := Category.id_comp _ }⟩⟩
  letI : ConnectedSpace (P₁).left := projective_line_connected
  intro F d
  letI : (P₁).left.Over S := ⟨(P₁).hom⟩
  letI : Y.left.Over S := ⟨Y.hom⟩
  letI : IsProper (Y.left ↘ S) := inferInstanceAs (IsProper Y.hom)
  letI : (P₁).left.IsCurveOver ℂ := projectiveLine_isCurveOver
  letI : IsNoetherian (P₁).left := isNoetherian_of_finiteType (P₁).hom
  obtain ⟨V, hV, s, hcycle, hclass⟩ := stableMapPoint_normalizedComponentSums Y F
  letI := hV
  let L := (InvertibleSheaf.pullback π.left).obj projectiveLineO1
  have hp : ∀ v, oneCyclePairing Y.hom L
      (HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.stable_map_image_cycle.imageCycle (s v).left) =
      InvertibleSheaf.eulerDegree ℂ
        ((InvertibleSheaf.pullback ((s v).left ≫ π.left)).obj projectiveLineO1) := by
    intro v
    exact (curveImageCyclePairing (P₁).left Y.left (s v).left (Over.w (s v)) L).trans
      (eulerDegree_pullback_comp (s v).left π.left projectiveLineO1)
  have h := projectiveLine_sum_integralHomologyMap_eq_sum_eulerDegree_smul s π
  have hs := congrArg (IntegralKronecker.homologyComparison (complexAnalytification.obj P₁) 2) h
  rw [IntegralKronecker.homologyComparison_naturality, map_zsmul,
    AddEquiv.apply_symm_apply] at hs
  simp only [IntegralKronecker.integralHomologyMap_def] at hs
  have hnef : LineBundleClass.IsNef ℂ ((P₁).left ↘ S)
      (LineBundleClass.mk projectiveLineO1) := by
    apply (LineBundleClass.isNef_iff_eulerDegree_nonneg (k := ℂ) (X := (P₁).left)
      (AlgebraicGeometry.Scheme.IsCurveOver.topologicalKrullDim_eq_one ℂ)).2
    rw [LineBundleClass.eulerDegree_mk, projectiveLineO1_eulerDegree]
    exact zero_le_one
  have hd : d = ∑ v, InvertibleSheaf.eulerDegree ℂ
        ((InvertibleSheaf.pullback ((s v).left ≫ π.left)).obj projectiveLineO1) := by
    unfold d
    rw [hcycle, map_sum]
    exact Finset.sum_congr rfl fun v _ => hp v
  rw [hd, ← hclass]
  refine ⟨Finset.sum_nonneg ?_, hs⟩
  intro v _
  have hn := hnef.intersectionNumber_nonneg_of_isCurveOver
    ((s v).left ≫ π.left) (Over.w (s v ≫ π)).symm
  rwa [LineBundleClass.intersectionNumber_def, LineBundleClass.pullback_mk,
    LineBundleClass.eulerDegree_mk] at hn

end HodgeAtoms

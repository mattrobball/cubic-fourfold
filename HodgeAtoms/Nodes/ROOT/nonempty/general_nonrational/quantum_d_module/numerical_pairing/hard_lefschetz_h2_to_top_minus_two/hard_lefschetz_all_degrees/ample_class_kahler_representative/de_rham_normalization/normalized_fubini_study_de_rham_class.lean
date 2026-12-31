module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.hard_lefschetz_h2_to_top_minus_two.hard_lefschetz_all_degrees.ample_class_kahler_representative.normalized_fubini_study_metric
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.hard_lefschetz_h2_to_top_minus_two.hard_lefschetz_all_degrees.ample_class_kahler_representative.standard_projective_complex_point_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.hard_lefschetz_h2_to_top_minus_two.hard_lefschetz_all_degrees.ample_class_kahler_representative.de_rham_normalization.complex_coefficient_image
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.de_rham_class
public import TauCeti.Geometry.Manifold.Instances.ComplexProjectiveSpace.Basic
public import TauCeti.Geometry.Symplectic.Manifold.Kahler
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.hard_lefschetz_h2_to_top_minus_two.hard_lefschetz_all_degrees.ample_class_kahler_representative.de_rham_normalization.normalized_fubini_study_native_class
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.hard_lefschetz_h2_to_top_minus_two.hard_lefschetz_all_degrees.ample_class_kahler_representative.de_rham_normalization.integral_class_real_image_complexification
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.hard_lefschetz_h2_to_top_minus_two.hard_lefschetz_all_degrees.ample_class_kahler_representative.de_rham_normalization.standard_o1_complex_chern_pullback_neg_euler
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.hard_lefschetz_h2_to_top_minus_two.hard_lefschetz_all_degrees.ample_class_kahler_representative.de_rham_normalization.kahler_form_pullback_de_rham_class
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.hard_lefschetz_h2_to_top_minus_two.hard_lefschetz_all_degrees.ample_class_kahler_representative.standard_projective_complex_point_map.api
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.de_rham_class.of_real
import SymplecticGeometry.Topology.VectorBundle.Orientation.Complex.Tensor
import TauCeti.AlgebraicTopology.Cohomology.Point
import TauCeti.LinearAlgebra.Projectivization.Basic

@[expose] public section

open AlgebraicGeometry CategoryTheory
open scoped Manifold ContDiff TauCeti.ComplexManifold TensorProduct

namespace HodgeAtoms

/-- The normalized Fubini–Study form on analytic projective space represents the complex
image of `c₁(O(1))`, transported along the homogeneous-coordinate comparison. -/
@[blueprint "normalized_fubini_study_de_rham_class"]
theorem normalizedFubiniStudyDeRhamClass
    (n : ℕ)
    [SecondCountableTopology (TauCeti.ComplexProjectiveSpace n)]
    [IsManifold 𝓘(ℝ, Fin n → ℂ) ∞ (TauCeti.ComplexProjectiveSpace n)]
    (G : TauCeti.SmoothTwoForm 𝓘(ℝ, Fin n → ℂ) (TauCeti.ComplexProjectiveSpace n))
    (hG : G.IsKahler (TauCeti.SmoothAlmostComplexStructure.ofComplexManifold (Fin n → ℂ) (TauCeti.ComplexProjectiveSpace n)))
    (hFS : IsNormalizedFubiniStudyMetric G)
    [SmoothOfRelativeDimension n (standardProjectiveO1 n).1.hom]
    [T2Space (ComplexPoint (standardProjectiveO1 n).1)]
    [SecondCountableTopology (ComplexPoint (standardProjectiveO1 n).1)] :
    ∃ η : (closedForms (Fin n → ℂ) (TauCeti.ComplexProjectiveSpace n)).1 2,
      (η.1 : ∀ x : TauCeti.ComplexProjectiveSpace n,
          TangentSpace 𝓘(ℝ, Fin n → ℂ) x [⋀^Fin 2]→L[ℝ] ℂ) =
        (TauCeti.SmoothForm.mapCoeff Complex.ofRealCLM G).1 ∧
      (deRhamClass (E := Fin n → ℂ) (TauCeti.ComplexProjectiveSpace n)).1 2 η =
        ((TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) 2).map
          (Opposite.op (TopCat.ofHom (standardProjectiveComplexPointMap n)))).hom
          (complexCoefficientImage (standardProjectiveO1 n).1 n (standardProjectiveO1 n).2) := by
  cases n with
  | zero =>
    let α : TauCeti.closedForms 𝓘(ℝ, Fin 0 → ℂ) (TauCeti.ComplexProjectiveSpace 0) 2 :=
      ⟨G, hG.isClosed.mem_closedForms⟩
    refine ⟨TauCeti.closedForms.ofReal _ α, ?_, ?_⟩
    · exact congrArg Subtype.val (TauCeti.closedForms.coe_ofReal _ α)
    · rw [HodgeAtoms.deRhamClass_ofReal, normalizedFubiniStudyNativeClass 0 α hFS,
        TensorProduct.tmul_neg, map_neg, singularCohomologyComplexification_naturality]
      haveI : Subsingleton (Projectivization ℂ (Fin (0 + 1) → ℂ)) :=
        TauCeti.projectivization_subsingleton_iff_rank_le_one.mpr (by simp)
      haveI : Unique (Projectivization ℂ (Fin (0 + 1) → ℂ)) :=
        ⟨⟨Projectivization.mk ℂ (fun _ => 1) (by
          intro h
          have h1 := congrFun h 0
          simp at h1)⟩, fun q => Subsingleton.elim q _⟩
      have hzC : ∀ x : (TopCat.of (Projectivization ℂ (Fin (0 + 1) → ℂ))).singularCohomology
          (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) 2, x = 0 := by
        haveI := ModuleCat.subsingleton_of_isZero
          (TauCeti.isZero_singularCohomology_point (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ)
            (TopCat.of (Projectivization ℂ (Fin (0 + 1) → ℂ))) (by norm_num : (2 : ℕ) ≠ 0))
        intro x
        exact Subsingleton.elim x 0
      have hMapEq : TopCat.ofHom (standardProjectiveComplexPointMap 0) =
          TopCat.ofHom (TauCeti.ComplexProjectiveSpace.homeomorphProjectivization 0).toContinuousMap ≫
            TopCat.ofHom ⟨AlgebraicGeometry.ComplexProjectiveSpace.projectivizationToComplexPoint (n := 0),
              AlgebraicGeometry.ComplexProjectiveSpace.continuous_projectivizationToComplexPoint (n := 0)⟩ ≫
            TopCat.ofHom (Point.continuousMap (Over.homMk (standardProjectiveComparison 0).inv
              (standardProjectiveComparison_inv_toBase 0))) := by
        apply ConcreteCategory.hom_ext
        intro q
        show standardProjectiveComplexPointMap 0 q = _
        rw [standardProjectiveComplexPointMap_apply]
        rfl
      rw [TauCeti.singularCohomologyFunctor_map, hMapEq]
      erw [Quiver.Hom.unop_op]
      rw [TopCat.singularCohomologyMap_comp, TopCat.singularCohomologyMap_comp]
      change _ = (TopCat.singularCohomologyMap
            (TopCat.ofHom (TauCeti.ComplexProjectiveSpace.homeomorphProjectivization 0).toContinuousMap) 2).hom
          ((TopCat.singularCohomologyMap
            (TopCat.ofHom ⟨AlgebraicGeometry.ComplexProjectiveSpace.projectivizationToComplexPoint (n := 0),
              AlgebraicGeometry.ComplexProjectiveSpace.continuous_projectivizationToComplexPoint (n := 0)⟩) 2).hom
            ((TopCat.singularCohomologyMap
              (TopCat.ofHom (Point.continuousMap (Over.homMk (standardProjectiveComparison 0).inv
                (standardProjectiveComparison_inv_toBase 0)))) 2).hom
              (complexCoefficientImage (standardProjectiveO1 0).1 0 (standardProjectiveO1 0).2)))
      erw [hzC (singularCohomologyComplexification
          (TopCat.of (Projectivization ℂ (Fin (0 + 1) → ℂ))) 2
          (1 ⊗ₜ[ℝ] ((TopCat.of (Projectivization ℂ (Fin (0 + 1) → ℂ))).singularCohomologyRealImageAddMonoidHom 2
            (((TopCat.of (Projectivization ℂ (Fin (0 + 1) → ℂ))).uliftIntegralCohomologyIso 2).inv
              (Projectivization.hyperplaneClass (Fin (0 + 1) → ℂ)))))),
        hzC ((TopCat.singularCohomologyMap
            (TopCat.ofHom ⟨AlgebraicGeometry.ComplexProjectiveSpace.projectivizationToComplexPoint (n := 0),
              AlgebraicGeometry.ComplexProjectiveSpace.continuous_projectivizationToComplexPoint (n := 0)⟩) 2).hom
          ((TopCat.singularCohomologyMap
            (TopCat.ofHom (Point.continuousMap (Over.homMk (standardProjectiveComparison 0).inv
              (standardProjectiveComparison_inv_toBase 0)))) 2).hom
            (complexCoefficientImage (standardProjectiveO1 0).1 0 (standardProjectiveO1 0).2)))]
      exact (congrArg Neg.neg (map_zero _)).trans (neg_zero.trans (map_zero _).symm)
  | succ m =>
    let α : TauCeti.closedForms 𝓘(ℝ, Fin (m + 1) → ℂ)
        (TauCeti.ComplexProjectiveSpace (m + 1)) 2 :=
      ⟨G, hG.isClosed.mem_closedForms⟩
    refine ⟨TauCeti.closedForms.ofReal _ α, ?_, ?_⟩
    · exact congrArg Subtype.val (TauCeti.closedForms.coe_ofReal _ α)
    · letI : ∀ x : Projectivization ℂ (Fin (m + 1 + 1) → ℂ),
          TopologicalSpace ((Projectivization.twistCore (𝕜 := ℂ) (n := m + 1) 1).Fiber x) :=
        fun x => VectorBundleCore.topologicalSpaceFiber _ x
      letI : ∀ x : Projectivization ℂ (Fin (m + 1 + 1) → ℂ),
          AddCommGroup ((Projectivization.twistCore (𝕜 := ℂ) (n := m + 1) 1).Fiber x) :=
        fun x => VectorBundleCore.addCommGroupFiber _ x
      letI : ∀ x : Projectivization ℂ (Fin (m + 1 + 1) → ℂ),
          Module ℂ ((Projectivization.twistCore (𝕜 := ℂ) (n := m + 1) 1).Fiber x) :=
        fun x => VectorBundleCore.moduleFiber _ x
      letI : ∀ x : Projectivization ℂ (Fin (m + 1 + 1) → ℂ),
          Module ℝ ((Projectivization.twistCore (𝕜 := ℂ) (n := m + 1) 1).Fiber x) :=
        fun x => Module.compHom _ (algebraMap ℝ ℂ)
      letI : FiberBundle ℂ (Projectivization.twistCore (𝕜 := ℂ) (n := m + 1) 1).Fiber :=
        VectorBundleCore.fiberBundle _
      letI : VectorBundle ℂ ℂ (Projectivization.twistCore (𝕜 := ℂ) (n := m + 1) 1).Fiber :=
        VectorBundleCore.vectorBundle _
      let euler : (TopCat.of (Projectivization ℂ (Fin (m + 1 + 1) → ℂ))).singularCohomology
          (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ (ModuleCat.of ℤ (ULift.{0} ℤ)) 2 :=
        TauCeti.complexEulerClass (r := 0) ℂ
          (Projectivization.twistCore (𝕜 := ℂ) (n := m + 1) 1).Fiber (by simp)
      have hInvHyp : ((TopCat.of (Projectivization ℂ (Fin (m + 1 + 1) → ℂ))).uliftIntegralCohomologyIso 2).inv
          (Projectivization.hyperplaneClass (Fin (m + 1 + 1) → ℂ)) = euler := by
        rw [← Projectivization.complexEulerClass_twistCore_one (n := m + 1)]
        exact Iso.hom_inv_id_apply _ _
      have hA := integralClassRationalToComplexEqComplexification
        (TopCat.of (Projectivization ℂ (Fin (m + 1 + 1) → ℂ))) 2 euler
      have hStdSplit :
          (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ) (M := ModuleCat.of ℂ ℂ)
              (TopCat.ofHom ⟨AlgebraicGeometry.ComplexProjectiveSpace.projectivizationToComplexPoint (n := m + 1),
                AlgebraicGeometry.ComplexProjectiveSpace.continuous_projectivizationToComplexPoint (n := m + 1)⟩) 2).hom
            ((TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ) (M := ModuleCat.of ℂ ℂ)
              (TopCat.ofHom (Point.continuousMap (Over.homMk (standardProjectiveComparison (m + 1)).inv
                (standardProjectiveComparison_inv_toBase (m + 1))))) 2).hom
              (complexCoefficientImage (standardProjectiveO1 (m + 1)).1 (m + 1)
                (standardProjectiveO1 (m + 1)).2)) =
          -rationalToComplexCohomology (TopCat.of (Projectivization ℂ (Fin (m + 1 + 1) → ℂ))) 2
            (((HomologicalComplex.homologyFunctor (ModuleCat.{0} ℚ) (ComplexShape.up ℕ) 2).mapIso
                (singularCochainULiftIso ℚ (TopCat.of (Projectivization ℂ (Fin (m + 1 + 1) → ℂ)))).1).hom
              (((singularCoefficientChange (Int.castRingHom ℚ)
                (TopCat.of (Projectivization ℂ (Fin (m + 1 + 1) → ℂ)))).1.2 2).hom euler)) := by
        have h := standardO1ComplexChernPullbackNegEuler m
        rw [← ModuleCat.comp_apply, ← TopCat.singularCohomologyMap_comp]
        exact h
      have hMapEq : TopCat.ofHom (standardProjectiveComplexPointMap (m + 1)) =
          TopCat.ofHom (TauCeti.ComplexProjectiveSpace.homeomorphProjectivization (m + 1)).toContinuousMap ≫
            TopCat.ofHom ⟨AlgebraicGeometry.ComplexProjectiveSpace.projectivizationToComplexPoint (n := m + 1),
              AlgebraicGeometry.ComplexProjectiveSpace.continuous_projectivizationToComplexPoint (n := m + 1)⟩ ≫
            TopCat.ofHom (Point.continuousMap (Over.homMk (standardProjectiveComparison (m + 1)).inv
              (standardProjectiveComparison_inv_toBase (m + 1)))) := by
        apply ConcreteCategory.hom_ext
        intro q
        show standardProjectiveComplexPointMap (m + 1) q = _
        rw [standardProjectiveComplexPointMap_apply]
        rfl
      rw [HodgeAtoms.deRhamClass_ofReal, normalizedFubiniStudyNativeClass (m + 1) α hFS,
        TensorProduct.tmul_neg, map_neg, singularCohomologyComplexification_naturality]
      erw [hInvHyp, ← hA]
      rw [TauCeti.singularCohomologyFunctor_map, hMapEq]
      erw [Quiver.Hom.unop_op]
      rw [TopCat.singularCohomologyMap_comp, TopCat.singularCohomologyMap_comp]
      change _ = (TopCat.singularCohomologyMap
            (TopCat.ofHom (TauCeti.ComplexProjectiveSpace.homeomorphProjectivization (m + 1)).toContinuousMap) 2).hom
          ((TopCat.singularCohomologyMap
            (TopCat.ofHom ⟨AlgebraicGeometry.ComplexProjectiveSpace.projectivizationToComplexPoint (n := m + 1),
              AlgebraicGeometry.ComplexProjectiveSpace.continuous_projectivizationToComplexPoint (n := m + 1)⟩) 2).hom
            ((TopCat.singularCohomologyMap
              (TopCat.ofHom (Point.continuousMap (Over.homMk (standardProjectiveComparison (m + 1)).inv
                (standardProjectiveComparison_inv_toBase (m + 1))))) 2).hom
              (complexCoefficientImage (standardProjectiveO1 (m + 1)).1 (m + 1)
                (standardProjectiveO1 (m + 1)).2)))
      rw [hStdSplit]
      exact (map_neg (TopCat.singularCohomologyMap
          (TopCat.ofHom (TauCeti.ComplexProjectiveSpace.homeomorphProjectivization (m + 1)).toContinuousMap) 2).hom
        (rationalToComplexCohomology (TopCat.of (Projectivization ℂ (Fin (m + 1 + 1) → ℂ))) 2
          (((HomologicalComplex.homologyFunctor (ModuleCat.{0} ℚ) (ComplexShape.up ℕ) 2).mapIso
              (singularCochainULiftIso ℚ (TopCat.of (Projectivization ℂ (Fin (m + 1 + 1) → ℂ)))).1).hom
            (((singularCoefficientChange (Int.castRingHom ℚ)
              (TopCat.of (Projectivization ℂ (Fin (m + 1 + 1) → ℂ)))).1.2 2).hom euler)))).symm
end HodgeAtoms

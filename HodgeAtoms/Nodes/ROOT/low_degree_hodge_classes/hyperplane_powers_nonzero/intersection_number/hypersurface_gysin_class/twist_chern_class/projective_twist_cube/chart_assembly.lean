module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.holomorphic_section_sheaf_morphism_fiberwise
public import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.hyperplane_powers_nonzero.intersection_number.hypersurface_gysin_class.twist_chern_class.projective_twist_cube.twist_multiplication_iso.mu11_isomorphism
public import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.hyperplane_powers_nonzero.intersection_number.projective_space_degree.hyperplane_restriction.projective_space_smooth_relative_dimension
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.algebraic_line_bundle_core_is_holomorphic
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.functorial_line_bundle_analytification.carrier
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.functorial_line_bundle_analytification.pointwise_evaluation_sheaf_morphism
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.transition_class_tensor_laws
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.ProjectiveHausdorff
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.curve_classes.pic_hyperplane.projective_space_picard_public.projectiveSpaceTwistInvertible
public import Mathlib.Data.Finsupp.Interval
public import TauCeti.AlgebraicGeometry.Modules.Tensor.Sections
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Monoidal

public section

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite MonoidalCategory
open scoped Manifold ContDiff TensorProduct

namespace HodgeAtoms

attribute [local instance] MvPolynomial.gradedAlgebra

theorem projectiveTwistChartAssembly :
    let A : ℕ → Submodule ℂ (MvPolynomial (Fin 6) ℂ) :=
      MvPolynomial.homogeneousSubmodule (Fin 6) ℂ
    let P5 : Over (Spec ↧ℂ) :=
      Over.mk (ProjectiveSpace.toBase (Fin 6) (Spec (CommRingCat.of ℂ)))
    ∀ (e : Proj A ≅ P5.left),
    let S_X := (Proj A).sheaf
    let F1 : (Proj A).Modules := Proj.twistingSheaf A 1
    let F2 : (Proj A).Modules := Proj.twistingSheaf A 2
    let F3 : (Proj A).Modules := Proj.twistingSheaf A 3
    let F12 : (Proj A).Modules := TauCeti.SheafOfModules.tensorProduct S_X F1 F1
    let F21 : (Proj A).Modules := TauCeti.SheafOfModules.tensorProduct S_X F2 F1
    let F123 : (Proj A).Modules := TauCeti.SheafOfModules.tensorProduct S_X F12 F1
    let σX := fun (Q S' : (Proj A).Modules) (W : (Proj A).Opens)
        (s : Γ(Q, W)) (t : Γ(S', W)) =>
      ((((Q.tensorUnderlyingIso S').hom ≫
        (TauCeti.SheafOfModules.tensorProductIso S_X Q S').inv).val.app (op W)).hom
        (AlgebraicGeometry.Scheme.Modules.tmulRight Q t s) :
        Γ(TauCeti.SheafOfModules.tensorProduct S_X Q S', W))
    let e11 := @CategoryTheory.asIso _ _ _ _
      (serreTwistMultiplication A (1 : ℤ) (1 : ℤ)) mu11_isomorphism
    let c11_1 : F123 ⟶ F21 :=
      (TauCeti.SheafOfModules.tensorProductCongrLeft S_X (N := F1) e11).hom
    let m21 : F21 ⟶ F3 := serreTwistMultiplication A (2 : ℤ) (1 : ℤ)
    let μ3 : F123 ⟶ F3 := c11_1 ≫ m21
    letI : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible (Proj A) F1 :=
      projectiveSpaceTwistInvertible 1
    letI : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible (Proj A) F3 :=
      projectiveSpaceTwistInvertible 3
    let F1_inv : TauCeti.AlgebraicGeometry.InvertibleSheaf (Proj A) := ⟨F1, inferInstance⟩
    let F3_inv : TauCeti.AlgebraicGeometry.InvertibleSheaf (Proj A) := ⟨F3, inferInstance⟩
    let O1 : TauCeti.AlgebraicGeometry.InvertibleSheaf P5.left :=
      (TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback e.inv).obj F1_inv
    let O3 : TauCeti.AlgebraicGeometry.InvertibleSheaf P5.left :=
      (TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback e.inv).obj F3_inv
    let eO1 : (Scheme.Modules.pullback e.inv).obj F1 ≅ O1.obj :=
      eqToIso (TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback_obj_obj e.inv F1_inv).symm
    let eO3 : (Scheme.Modules.pullback e.inv).obj F3 ≅ O3.obj :=
      eqToIso (TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback_obj_obj e.inv F3_inv).symm
    let O123 : P5.left.Modules := (Scheme.Modules.pullback e.inv).obj F123
    let μ3_P5 : O123 ⟶ O3.obj := (Scheme.Modules.pullback e.inv).map μ3 ≫ eO3.hom
    let η_e := (Scheme.Modules.pullbackPushforwardAdjunction e.inv).unit
    let L1 := generalAnalyticLineBundle P5 O1
    let L3 := generalAnalyticLineBundle P5 O3
    let I := 𝓘(ℂ, Fin 5 → ℂ)
    letI : SmoothOfRelativeDimension 5 P5.hom :=
      projective_space_smooth_relative_dimension 5
    letI : T2Space (ComplexPoint P5) := inferInstance
    letI : SecondCountableTopology (ComplexPoint P5) :=
      ChartedSpace.secondCountable_of_sigmaCompact (Fin 5 → ℂ) (ComplexPoint P5)
    letI : IsManifold I ω (ComplexPoint P5) := inferInstance
    letI : TopologicalSpace L1.TotalSpace := VectorBundleCore.toTopologicalSpace L1
    letI : TopologicalSpace L3.TotalSpace := VectorBundleCore.toTopologicalSpace L3
    letI : L1.IsContMDiff I ω := (algebraicLineBundleCore_isHolomorphic P5 O1).1 5
    letI : L3.IsContMDiff I ω := (algebraicLineBundleCore_isHolomorphic P5 O3).1 5
    let toScalar := ContinuousLinearEquiv.piUnique ℂ (fun _ : Fin 1 => ℂ)
    let L12 := (TauCeti.FiniteRankBundleCore.tensor
      (lineBundleFiniteRankCore ℂ L1.Fiber) (lineBundleFiniteRankCore ℂ L1.Fiber)).core.congrModel
        toScalar
    letI : TopologicalSpace L12.TotalSpace := VectorBundleCore.toTopologicalSpace L12
    letI : L12.IsContMDiff I ω := tensorLineBundleCore_isHolomorphic
      (X := ComplexPoint P5) (d := 5) L1.Fiber L1.Fiber
    let L123 := (TauCeti.FiniteRankBundleCore.tensor
      (lineBundleFiniteRankCore ℂ L12.Fiber) (lineBundleFiniteRankCore ℂ L1.Fiber)).core.congrModel
        toScalar
    letI : TopologicalSpace L123.TotalSpace := VectorBundleCore.toTopologicalSpace L123
    letI : L123.IsContMDiff I ω := tensorLineBundleCore_isHolomorphic
      (X := ComplexPoint P5) (d := 5) L12.Fiber L1.Fiber
    let H_P := TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin 5 → ℂ) (ComplexPoint P5)
    let R_P := TauCeti.SheafOfModules.ringCatSheaf H_P
    letI : MonoidalCategory (SheafOfModules R_P) := inferInstance
    letI : MonoidalCategory (PresheafOfModules R_P.obj) := inferInstance
    letI : (SheafOfModules.forget R_P).LaxMonoidal :=
      TauCeti.SheafOfModules.forgetLaxMonoidal H_P
    let t1 := TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible O1.obj
    let t3 := TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible O3.obj
    let S1 : SheafOfModules R_P := holomorphicSectionSheaf 5 (ComplexPoint P5) ℂ t1.I L1
    let S3 : SheafOfModules R_P := holomorphicSectionSheaf 5 (ComplexPoint P5) ℂ t3.I L3
    let S123 : SheafOfModules R_P :=
      holomorphicSectionSheaf 5 (ComplexPoint P5) ℂ (ComplexPoint P5) L123
    let S1_2 : SheafOfModules R_P := S1 ⊗ S1
    let S1_3 : SheafOfModules R_P := S1_2 ⊗ S1
    let incl : ∀ W : Opens (ComplexPoint P5), ContMDiffMap I I W (ComplexPoint P5) ω :=
      fun _ => ⟨Subtype.val, contMDiff_subtypeVal⟩
    letI : ∀ W : Opens (ComplexPoint P5), ContMDiffVectorBundle ω ℂ (⇑(incl W) *ᵖ L1.Fiber) I :=
      fun W => ContMDiffVectorBundle.pullback ℂ L1.Fiber _ (incl W)
    letI : ∀ W : Opens (ComplexPoint P5), ContMDiffVectorBundle ω ℂ (⇑(incl W) *ᵖ L3.Fiber) I :=
      fun W => ContMDiffVectorBundle.pullback ℂ L3.Fiber _ (incl W)
    letI : ∀ W : Opens (ComplexPoint P5), ContMDiffVectorBundle ω ℂ (⇑(incl W) *ᵖ L123.Fiber) I :=
      fun W => ContMDiffVectorBundle.pullback ℂ L123.Fiber _ (incl W)
    let eval1 : ∀ W : Opens (ComplexPoint P5), S1.val.obj (op W) → W → ℂ :=
      fun _ s x => TauCeti.holomorphicSectionSheaf.toFun I ℂ L1.Fiber s x
    let eval3 : ∀ W : Opens (ComplexPoint P5), S3.val.obj (op W) → W → ℂ :=
      fun _ s x => TauCeti.holomorphicSectionSheaf.toFun I ℂ L3.Fiber s x
    let eval123 : ∀ W : Opens (ComplexPoint P5), S123.val.obj (op W) → W → ℂ :=
      fun _ s x => TauCeti.holomorphicSectionSheaf.toFun I ℂ L123.Fiber s x
    -- the analytic point map P → X (complex points to Zariski points) and analytification pullback
    let a : TopCat.of (ComplexPoint P5) ⟶ P5.left.toTopCat :=
      TopCat.ofHom ⟨Point.underlying, ComplexPoint.continuous_underlying_to_zariski P5⟩
    letI : (Opens.map a).IsContinuous
        (Opens.grothendieckTopology P5.left)
        (Opens.grothendieckTopology (ComplexPoint P5)) :=
      Functor.isContinuous_of_coverPreserving
        (compatiblePreserving_opens_map a) (coverPreserving_opens_map a)
    let φ : P5.left.ringCatSheaf ⟶
        ((Opens.map a).sheafPushforwardContinuous RingCat
          (Opens.grothendieckTopology P5.left)
          (Opens.grothendieckTopology (ComplexPoint P5))).obj R_P :=
      pointwiseEvaluationRingSheafMorphism P5 5 a rfl
    letI : (PresheafOfModules.pushforward (F := Opens.map a) φ.hom).IsRightAdjoint :=
      PresheafOfModules.instIsRightAdjointPushforward (F := Opens.map a) φ.hom
    letI : (SheafOfModules.pushforward (F := Opens.map a) φ).IsRightAdjoint :=
      SheafOfModules.instIsRightAdjointPushforward (F := Opens.map a) φ
    let O1_h : SheafOfModules R_P := analytificationOfModule P5 5 O1.obj
    let O3_h : SheafOfModules R_P := analytificationOfModule P5 5 O3.obj
    let O123_h : SheafOfModules R_P := analytificationOfModule P5 5 O123
    let eO1_h : O1_h ≅ (SheafOfModules.pullback (F := Opens.map a) φ).obj O1.obj :=
      eqToIso (analytificationOfModule_eq_pullback_pointwiseEvaluation P5 5 O1.obj a rfl)
    let eO3_h : O3_h ≅ (SheafOfModules.pullback (F := Opens.map a) φ).obj O3.obj :=
      eqToIso (analytificationOfModule_eq_pullback_pointwiseEvaluation P5 5 O3.obj a rfl)
    let eO123_h : O123_h ≅ (SheafOfModules.pullback (F := Opens.map a) φ).obj O123 :=
      eqToIso (analytificationOfModule_eq_pullback_pointwiseEvaluation P5 5 O123 a rfl)
    let O1_h_2 : SheafOfModules R_P := O1_h ⊗ O1_h
    let O1_h_3 : SheafOfModules R_P := O1_h_2 ⊗ O1_h
    let μ3_h : O123_h ⟶ O3_h :=
      eO123_h.hom ≫ (SheafOfModules.pullback (F := Opens.map a) φ).map μ3_P5 ≫ eO3_h.inv
    let η_φ := (SheafOfModules.pullbackPushforwardAdjunction (F := Opens.map a) φ).unit
    let σP := fun (Q S' : SheafOfModules R_P) (W : (Opens (ComplexPoint P5))ᵒᵖ)
        (x : (Q.val ⊗ S'.val).obj W) =>
      ((Functor.LaxMonoidal.μ (SheafOfModules.forget R_P) Q S').app W).hom x
    -- the standard Zariski chart D₊(x_i) of Proj R, transported to P5, and the analytic chart U_i
    let V : Fin 6 → P5.left.Opens := fun i =>
      e.inv ⁻¹ᵁ Proj.basicOpen A (MvPolynomial.X i)
    let U : Fin 6 → Opens (ComplexPoint P5) := fun i => (Opens.map a).obj (V i)
    -- the canonical algebraic frames on D₊(x_i) induced by x_i and x_i³
    let σ1 : ∀ i : Fin 6, Γ(F1, Proj.basicOpen A (MvPolynomial.X i)) := fun i =>
      F1.presheaf.map (homOfLE le_top).op
        (AlgebraicGeometry.Proj.toTwistingSheaf A (j := 1) rfl ⊤ ⟨MvPolynomial.X i, MvPolynomial.isHomogeneous_X ℂ i⟩)
    let σ3 : ∀ i : Fin 6, Γ(F3, Proj.basicOpen A (MvPolynomial.X i)) := fun i =>
      F3.presheaf.map (homOfLE le_top).op
        (AlgebraicGeometry.Proj.toTwistingSheaf A (j := 3) rfl ⊤
          ⟨MvPolynomial.X i ^ 3, (MvPolynomial.isHomogeneous_X ℂ i).pow 3⟩)
    let τ1 : ∀ i : Fin 6, Γ(O1.obj, V i) := fun i =>
      (eO1.hom.val.app (op (V i))).hom
        (((η_e.app F1).val.app (op (Proj.basicOpen A (MvPolynomial.X i)))).hom (σ1 i))
    let τ3 : ∀ i : Fin 6, Γ(O3.obj, V i) := fun i =>
      (eO3.hom.val.app (op (V i))).hom
        (((η_e.app F3).val.app (op (Proj.basicOpen A (MvPolynomial.X i)))).hom (σ3 i))
    -- the analytified chart frames on U_i
    let e1_h : ∀ i : Fin 6, O1_h.val.obj (op (U i)) := fun i =>
      (eO1_h.inv.val.app (op (U i))).hom (((η_φ.app O1.obj).val.app (op (V i))).hom (τ1 i))
    let e3_h : ∀ i : Fin 6, O3_h.val.obj (op (U i)) := fun i =>
      (eO3_h.inv.val.app (op (U i))).hom (((η_φ.app O3.obj).val.app (op (V i))).hom (τ3 i))
    let e123_tensor : ∀ i : Fin 6, O1_h_3.val.obj (op (U i)) := fun i =>
      σP O1_h_2 O1_h (op (U i))
        (σP O1_h O1_h (op (U i)) (e1_h i ⊗ₜ e1_h i) ⊗ₜ e1_h i)
    -- the fibre value at z of the x_i-frame of L₁ and the x_i³-frame of L₃
    let c1 : Fin 6 → ComplexPoint P5 → ℂ := fun i z =>
      Point.evaluate (V i ⊓ t1.X (L1.indexAt z))
        (Scheme.Modules.trivializationCoordinate O1.obj (t1.iso (L1.indexAt z))
          (homOfLE inf_le_right)
          (O1.obj.presheaf.map (homOfLE inf_le_left).op (τ1 i))) z
    let c3 : Fin 6 → ComplexPoint P5 → ℂ := fun i z =>
      Point.evaluate (V i ⊓ t3.X (L3.indexAt z))
        (Scheme.Modules.trivializationCoordinate O3.obj (t3.iso (L3.indexAt z))
          (homOfLE inf_le_right)
          (O3.obj.presheaf.map (homOfLE inf_le_left).op (τ3 i))) z
    ∀ (θ : O123_h ≅ O1_h_3) (ι1 : O1_h ≅ S1) (ι3 : O3_h ≅ S3) (η_S : S1_3 ≅ S123)
      (hμ3_iso : IsIso μ3_h)
      (hPureChart : ∀ i : Fin 6,
        let u123 : O123_h.val.obj (op (U i)) :=
          (eO123_h.inv.val.app (op (U i))).hom
            (((η_φ.app O123).val.app (op (V i))).hom
              (((η_e.app F123).val.app (op (Proj.basicOpen A (MvPolynomial.X i)))).hom
                (σX F12 F1 (Proj.basicOpen A (MvPolynomial.X i))
                  (σX F1 F1 (Proj.basicOpen A (MvPolynomial.X i)) (σ1 i) (σ1 i)) (σ1 i))))
        (θ.hom.val.app (op (U i))).hom u123 = e123_tensor i)
      (hμframeHyp : ∀ i : Fin 6,
        (μ3.val.app (op (Proj.basicOpen A (MvPolynomial.X i)))).hom
            (σX F12 F1 (Proj.basicOpen A (MvPolynomial.X i))
              (σX F1 F1 (Proj.basicOpen A (MvPolynomial.X i)) (σ1 i) (σ1 i)) (σ1 i)) =
          σ3 i)
      (hFrames : ∀ i : Fin 6,
        (∀ x : U i, eval1 (U i) ((ι1.hom.val.app (op (U i))).hom ((((eqToHom (analytificationOfModule_eq_pullback_pointwiseEvaluation P5 5 O1.obj a rfl).symm).val.app (op (U i))).hom (((η_φ.app O1.obj).val.app (op (V i))).hom (((η_e.app F1).val.app (op (Proj.basicOpen A (MvPolynomial.X i)))).hom (Proj.twistingSheaf.chartGenerator 1 (MvPolynomial.X i) ((MvPolynomial.mem_homogeneousSubmodule 1 _).2 (MvPolynomial.isHomogeneous_X ℂ i)) (Proj.basicOpen A (MvPolynomial.X i)) le_rfl)))))) x = (Point.evaluate (V i ⊓ t1.X (L1.indexAt x.1)) (Scheme.Modules.trivializationCoordinate O1.obj (t1.iso (L1.indexAt x.1)) (homOfLE inf_le_right) (O1.obj.presheaf.map (homOfLE inf_le_left).op (((η_e.app F1).val.app (op (Proj.basicOpen A (MvPolynomial.X i)))).hom (Proj.twistingSheaf.chartGenerator 1 (MvPolynomial.X i) ((MvPolynomial.mem_homogeneousSubmodule 1 _).2 (MvPolynomial.isHomogeneous_X ℂ i)) (Proj.basicOpen A (MvPolynomial.X i)) le_rfl)))) x.1)) ∧
        (∀ x : U i, eval3 (U i) ((ι3.hom.val.app (op (U i))).hom ((((eqToHom (analytificationOfModule_eq_pullback_pointwiseEvaluation P5 5 O3.obj a rfl).symm).val.app (op (U i))).hom (((η_φ.app O3.obj).val.app (op (V i))).hom (((η_e.app F3).val.app (op (Proj.basicOpen A (MvPolynomial.X i)))).hom (Proj.twistingSheaf.chartGenerator 3 (MvPolynomial.X i) ((MvPolynomial.mem_homogeneousSubmodule 1 _).2 (MvPolynomial.isHomogeneous_X ℂ i)) (Proj.basicOpen A (MvPolynomial.X i)) le_rfl)))))) x = (Point.evaluate (V i ⊓ t3.X (L3.indexAt x.1)) (Scheme.Modules.trivializationCoordinate O3.obj (t3.iso (L3.indexAt x.1)) (homOfLE inf_le_right) (O3.obj.presheaf.map (homOfLE inf_le_left).op (((η_e.app F3).val.app (op (Proj.basicOpen A (MvPolynomial.X i)))).hom (Proj.twistingSheaf.chartGenerator 3 (MvPolynomial.X i) ((MvPolynomial.mem_homogeneousSubmodule 1 _).2 (MvPolynomial.isHomogeneous_X ℂ i)) (Proj.basicOpen A (MvPolynomial.X i)) le_rfl)))) x.1)))
      (hEvalS : ∀ (W : Opens (ComplexPoint P5)) (s₁ s₂ s₃ : S1.val.obj (op W)) (x : W),
        eval123 W
          ((η_S.hom.val.app (op W)).hom
            (σP S1_2 S1 (op W) (σP S1 S1 (op W) (s₁ ⊗ₜ s₂) ⊗ₜ s₃))) x =
          (eval1 W s₁ x * eval1 W s₂ x) * eval1 W s₃ x),
    (∀ i : Fin 6,
        (∀ x : U i, eval1 (U i) ((ι1.hom.val.app (op (U i))).hom (e1_h i)) x = c1 i x.1) ∧
        (∀ x : U i, eval3 (U i) ((ι3.hom.val.app (op (U i))).hom (e3_h i)) x = c3 i x.1)) ∧
      (∀ (W : Opens (ComplexPoint P5)) (s₁ s₂ s₃ : S1.val.obj (op W)) (x : W),
        eval123 W
          ((η_S.hom.val.app (op W)).hom
            (σP S1_2 S1 (op W) (σP S1 S1 (op W) (s₁ ⊗ₜ s₂) ⊗ₜ s₃))) x =
          (eval1 W s₁ x * eval1 W s₂ x) * eval1 W s₃ x) ∧
      (∀ i : Fin 6, ((θ.inv ≫ μ3_h).val.app (op (U i))).hom (e123_tensor i) = e3_h i) := by
  intro A P5 e S_X F1 F2 F3 F12 F21 F123 σX e11 c11_1 m21 μ3 F1_inv F3_inv O1 O3 eO1 eO3
    O123 μ3_P5 η_e L1 L3 I toScalar L12 L123 H_P R_P t1 t3 S1 S3 S123 S1_2 S1_3 incl eval1
    eval3 eval123 a φ O1_h O3_h O123_h eO1_h eO3_h eO123_h O1_h_2 O1_h_3 μ3_h η_φ σP V U
    σ1 σ3 τ1 τ3 e1_h e3_h e123_tensor c1 c3 θ ι1 ι3 η_S hμ3_iso hPureChart hμframeHyp
    hFrames hEvalS
  letI : (Opens.map a).IsContinuous
      (Opens.grothendieckTopology P5.left)
      (Opens.grothendieckTopology (ComplexPoint P5)) :=
    Functor.isContinuous_of_coverPreserving
      (compatiblePreserving_opens_map a) (coverPreserving_opens_map a)
  letI : (PresheafOfModules.pushforward (F := Opens.map a) φ.hom).IsRightAdjoint :=
    PresheafOfModules.instIsRightAdjointPushforward (F := Opens.map a) φ.hom
  letI : (SheafOfModules.pushforward (F := Opens.map a) φ).IsRightAdjoint :=
    SheafOfModules.instIsRightAdjointPushforward (F := Opens.map a) φ
  have hσ1_eq : ∀ i : Fin 6,
      Proj.twistingSheaf.chartGenerator 1 (MvPolynomial.X i)
        ((MvPolynomial.mem_homogeneousSubmodule 1 _).2 (MvPolynomial.isHomogeneous_X ℂ i))
        (Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ) (MvPolynomial.X i))
        le_rfl = σ1 i := by
    intro i
    apply Proj.twistingSheaf.ext
    intro x
    rw [Proj.twistingSheaf.chartGenerator_apply]
    change Localization.mk ((MvPolynomial.X i : MvPolynomial (Fin 6) ℂ) ^ 1)
        ⟨(MvPolynomial.X i) ^ 0, _⟩ =
      Localization.mk (MvPolynomial.X i : MvPolynomial (Fin 6) ℂ) 1
    simp only [pow_one, pow_zero]
    rfl
  have hσ3_eq : ∀ i : Fin 6,
      Proj.twistingSheaf.chartGenerator 3 (MvPolynomial.X i)
        ((MvPolynomial.mem_homogeneousSubmodule 1 _).2 (MvPolynomial.isHomogeneous_X ℂ i))
        (Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ) (MvPolynomial.X i))
        le_rfl = σ3 i := by
    intro i
    apply Proj.twistingSheaf.ext
    intro x
    rw [Proj.twistingSheaf.chartGenerator_apply]
    change Localization.mk ((MvPolynomial.X i : MvPolynomial (Fin 6) ℂ) ^ 3)
        ⟨(MvPolynomial.X i) ^ 0, _⟩ =
      Localization.mk ((MvPolynomial.X i : MvPolynomial (Fin 6) ℂ) ^ 3) 1
    simp only [pow_zero]
    rfl
  refine ⟨?_, ?_, fun i => ?_⟩
  · intro i
    refine ⟨fun x => ?_, fun x => ?_⟩
    · have h1 := (hFrames i).1 x
      dsimp only at h1
      rw [hσ1_eq i] at h1
      exact h1
    · have h3 := (hFrames i).2 x
      dsimp only at h3
      rw [hσ3_eq i] at h3
      exact h3
  · intro W s₁ s₂ s₃ x
    exact hEvalS W s₁ s₂ s₃ x
  · let u123 : O123_h.val.obj (op (U i)) :=
      (eO123_h.inv.val.app (op (U i))).hom
        (((η_φ.app O123).val.app (op (V i))).hom
          (((η_e.app F123).val.app (op (Proj.basicOpen A (MvPolynomial.X i)))).hom
            (σX F12 F1 (Proj.basicOpen A (MvPolynomial.X i))
              (σX F1 F1 (Proj.basicOpen A (MvPolynomial.X i)) (σ1 i) (σ1 i)) (σ1 i))))
    have hα : (θ.hom.val.app (op (U i))).hom u123 = e123_tensor i :=
      hPureChart i
    have ha : (eO123_h.hom.val.app (op (U i))).hom u123 =
        ((η_φ.app O123).val.app (op (V i))).hom
          (((η_e.app F123).val.app (op (Proj.basicOpen A (MvPolynomial.X i)))).hom
            (σX F12 F1 (Proj.basicOpen A (MvPolynomial.X i))
              (σX F1 F1 (Proj.basicOpen A (MvPolynomial.X i)) (σ1 i) (σ1 i)) (σ1 i))) := by
      have hc : (((eO123_h.inv ≫ eO123_h.hom).val.app (op (U i))).hom
            (((η_φ.app O123).val.app (op (V i))).hom
              (((η_e.app F123).val.app (op (Proj.basicOpen A (MvPolynomial.X i)))).hom
                (σX F12 F1 (Proj.basicOpen A (MvPolynomial.X i))
                  (σX F1 F1 (Proj.basicOpen A (MvPolynomial.X i)) (σ1 i) (σ1 i))
                  (σ1 i))))) =
          (eO123_h.hom.val.app (op (U i))).hom
            ((eO123_h.inv.val.app (op (U i))).hom
              (((η_φ.app O123).val.app (op (V i))).hom
                (((η_e.app F123).val.app (op (Proj.basicOpen A (MvPolynomial.X i)))).hom
                  (σX F12 F1 (Proj.basicOpen A (MvPolynomial.X i))
                    (σX F1 F1 (Proj.basicOpen A (MvPolynomial.X i)) (σ1 i) (σ1 i))
                    (σ1 i))))) := rfl
      rw [← hc, Iso.inv_hom_id]
      simpa only [SheafOfModules.id_val, PresheafOfModules.id_app, ModuleCat.hom_id,
        LinearMap.id_apply]
    have hb : (((SheafOfModules.pullback (F := Opens.map a) φ).map μ3_P5).val.app
          (op (U i))).hom
          (((η_φ.app O123).val.app (op (V i))).hom
            (((η_e.app F123).val.app (op (Proj.basicOpen A (MvPolynomial.X i)))).hom
              (σX F12 F1 (Proj.basicOpen A (MvPolynomial.X i))
                (σX F1 F1 (Proj.basicOpen A (MvPolynomial.X i)) (σ1 i) (σ1 i))
                (σ1 i)))) =
        ((η_φ.app O3.obj).val.app (op (V i))).hom
          ((μ3_P5.val.app (op (V i))).hom
            (((η_e.app F123).val.app (op (Proj.basicOpen A (MvPolynomial.X i)))).hom
              (σX F12 F1 (Proj.basicOpen A (MvPolynomial.X i))
                (σX F1 F1 (Proj.basicOpen A (MvPolynomial.X i)) (σ1 i) (σ1 i))
                (σ1 i)))) := by
      have hnat := congrArg (fun m => (m.val.app (op (V i))).hom
          (((η_e.app F123).val.app (op (Proj.basicOpen A (MvPolynomial.X i)))).hom
            (σX F12 F1 (Proj.basicOpen A (MvPolynomial.X i))
              (σX F1 F1 (Proj.basicOpen A (MvPolynomial.X i)) (σ1 i) (σ1 i)) (σ1 i))))
        (η_φ.naturality μ3_P5)
      have hnat' : ((η_φ.app O3.obj).val.app (op (V i))).hom
            ((μ3_P5.val.app (op (V i))).hom
              (((η_e.app F123).val.app (op (Proj.basicOpen A (MvPolynomial.X i)))).hom
                (σX F12 F1 (Proj.basicOpen A (MvPolynomial.X i))
                  (σX F1 F1 (Proj.basicOpen A (MvPolynomial.X i)) (σ1 i) (σ1 i)) (σ1 i)))) =
          (((SheafOfModules.pullback (F := Opens.map a) φ ⋙
              SheafOfModules.pushforward φ).map μ3_P5).val.app (op (V i))).hom
            (((η_φ.app O123).val.app (op (V i))).hom
              (((η_e.app F123).val.app (op (Proj.basicOpen A (MvPolynomial.X i)))).hom
                (σX F12 F1 (Proj.basicOpen A (MvPolynomial.X i))
                  (σX F1 F1 (Proj.basicOpen A (MvPolynomial.X i)) (σ1 i) (σ1 i)) (σ1 i)))) := hnat
      have hnat'' : ((η_φ.app O3.obj).val.app (op (V i))).hom
            ((μ3_P5.val.app (op (V i))).hom
              (((η_e.app F123).val.app (op (Proj.basicOpen A (MvPolynomial.X i)))).hom
                (σX F12 F1 (Proj.basicOpen A (MvPolynomial.X i))
                  (σX F1 F1 (Proj.basicOpen A (MvPolynomial.X i)) (σ1 i) (σ1 i)) (σ1 i)))) =
          (((SheafOfModules.pushforward φ).map
              ((SheafOfModules.pullback (F := Opens.map a) φ).map μ3_P5)).val.app
            (op (V i))).hom
            (((η_φ.app O123).val.app (op (V i))).hom (((η_e.app F123).val.app (op (Proj.basicOpen A (MvPolynomial.X i)))).hom (σX F12 F1 (Proj.basicOpen A (MvPolynomial.X i)) (σX F1 F1 (Proj.basicOpen A (MvPolynomial.X i)) (σ1 i) (σ1 i)) (σ1 i)))) := hnat'
      rw [SheafOfModules.pushforward_map_val] at hnat''
      simp only [PresheafOfModules.pushforward_map_app_apply] at hnat''
      exact hnat''.symm
    have hc : (μ3_P5.val.app (op (V i))).hom
          (((η_e.app F123).val.app (op (Proj.basicOpen A (MvPolynomial.X i)))).hom
            (σX F12 F1 (Proj.basicOpen A (MvPolynomial.X i))
              (σX F1 F1 (Proj.basicOpen A (MvPolynomial.X i)) (σ1 i) (σ1 i)) (σ1 i))) =
        (eO3.hom.val.app (op (V i))).hom
          (((η_e.app F3).val.app (op (Proj.basicOpen A (MvPolynomial.X i)))).hom
            (σ3 i)) := by
      have hnat := congrArg (fun m => (m.val.app
          (op (Proj.basicOpen A (MvPolynomial.X i)))).hom
          (σX F12 F1 (Proj.basicOpen A (MvPolynomial.X i))
            (σX F1 F1 (Proj.basicOpen A (MvPolynomial.X i)) (σ1 i) (σ1 i)) (σ1 i)))
        (η_e.naturality μ3)
      calc (μ3_P5.val.app (op (V i))).hom
            (((η_e.app F123).val.app (op (Proj.basicOpen A (MvPolynomial.X i)))).hom
              (σX F12 F1 (Proj.basicOpen A (MvPolynomial.X i))
                (σX F1 F1 (Proj.basicOpen A (MvPolynomial.X i)) (σ1 i) (σ1 i)) (σ1 i)))
          = (eO3.hom.val.app (op (V i))).hom
              ((((Scheme.Modules.pullback e.inv).map μ3).val.app (op (V i))).hom
                (((η_e.app F123).val.app (op (Proj.basicOpen A (MvPolynomial.X i)))).hom
                  (σX F12 F1 (Proj.basicOpen A (MvPolynomial.X i))
                    (σX F1 F1 (Proj.basicOpen A (MvPolynomial.X i)) (σ1 i) (σ1 i))
                    (σ1 i)))) := by
            dsimp only [μ3_P5]
            rfl
        _ = (eO3.hom.val.app (op (V i))).hom
              (((η_e.app F3).val.app (op (Proj.basicOpen A (MvPolynomial.X i)))).hom
                ((μ3.val.app (op (Proj.basicOpen A (MvPolynomial.X i)))).hom
                  (σX F12 F1 (Proj.basicOpen A (MvPolynomial.X i))
                    (σX F1 F1 (Proj.basicOpen A (MvPolynomial.X i)) (σ1 i) (σ1 i))
                    (σ1 i)))) := by
            have hnat' : (((η_e.app F3).val.app (op (Proj.basicOpen A (MvPolynomial.X i)))).hom ((μ3.val.app (op (Proj.basicOpen A (MvPolynomial.X i)))).hom (σX F12 F1 (Proj.basicOpen A (MvPolynomial.X i)) (σX F1 F1 (Proj.basicOpen A (MvPolynomial.X i)) (σ1 i) (σ1 i)) (σ1 i)))) =
                (((Scheme.Modules.pullback e.inv ⋙ Scheme.Modules.pushforward e.inv).map μ3).val.app (op (Proj.basicOpen A (MvPolynomial.X i)))).hom ((((η_e.app F123).val.app (op (Proj.basicOpen A (MvPolynomial.X i)))).hom (σX F12 F1 (Proj.basicOpen A (MvPolynomial.X i)) (σX F1 F1 (Proj.basicOpen A (MvPolynomial.X i)) (σ1 i) (σ1 i)) (σ1 i)))) := hnat
            have hnat'' : (((η_e.app F3).val.app (op (Proj.basicOpen A (MvPolynomial.X i)))).hom ((μ3.val.app (op (Proj.basicOpen A (MvPolynomial.X i)))).hom (σX F12 F1 (Proj.basicOpen A (MvPolynomial.X i)) (σX F1 F1 (Proj.basicOpen A (MvPolynomial.X i)) (σ1 i) (σ1 i)) (σ1 i)))) =
                (((Scheme.Modules.pushforward e.inv).map ((Scheme.Modules.pullback e.inv).map μ3)).val.app (op (Proj.basicOpen A (MvPolynomial.X i)))).hom ((((η_e.app F123).val.app (op (Proj.basicOpen A (MvPolynomial.X i)))).hom (σX F12 F1 (Proj.basicOpen A (MvPolynomial.X i)) (σX F1 F1 (Proj.basicOpen A (MvPolynomial.X i)) (σ1 i) (σ1 i)) (σ1 i)))) := hnat'
            have hpush : (((Scheme.Modules.pushforward e.inv).map
                  ((Scheme.Modules.pullback e.inv).map μ3)).val.app
                (op (Proj.basicOpen A (MvPolynomial.X i)))).hom (((η_e.app F123).val.app (op (Proj.basicOpen A (MvPolynomial.X i)))).hom (σX F12 F1 (Proj.basicOpen A (MvPolynomial.X i)) (σX F1 F1 (Proj.basicOpen A (MvPolynomial.X i)) (σ1 i) (σ1 i)) (σ1 i))) =
              (((Scheme.Modules.pullback e.inv).map μ3).val.app (op (V i))).hom (((η_e.app F123).val.app (op (Proj.basicOpen A (MvPolynomial.X i)))).hom (σX F12 F1 (Proj.basicOpen A (MvPolynomial.X i)) (σX F1 F1 (Proj.basicOpen A (MvPolynomial.X i)) (σ1 i) (σ1 i)) (σ1 i))) :=
            congrArg (fun g => g (((η_e.app F123).val.app (op (Proj.basicOpen A (MvPolynomial.X i)))).hom (σX F12 F1 (Proj.basicOpen A (MvPolynomial.X i)) (σX F1 F1 (Proj.basicOpen A (MvPolynomial.X i)) (σ1 i) (σ1 i)) (σ1 i))))
              (AlgebraicGeometry.Scheme.Modules.pushforward_map_app e.inv
                ((Scheme.Modules.pullback e.inv).map μ3) (Proj.basicOpen A (MvPolynomial.X i)))
            exact congrArg ((eO3.hom.val.app (op (V i))).hom) (hpush.symm.trans hnat''.symm)
        _ = (eO3.hom.val.app (op (V i))).hom
              (((η_e.app F3).val.app (op (Proj.basicOpen A (MvPolynomial.X i)))).hom
                (σ3 i)) := by rw [hμframeHyp i]
    have hμ : (μ3_h.val.app (op (U i))).hom u123 = e3_h i := by
      calc (μ3_h.val.app (op (U i))).hom u123
          = (eO3_h.inv.val.app (op (U i))).hom
              ((((SheafOfModules.pullback (F := Opens.map a) φ).map μ3_P5).val.app
                (op (U i))).hom ((eO123_h.hom.val.app (op (U i))).hom u123)) := by
            dsimp only [μ3_h]
            rfl
        _ = (eO3_h.inv.val.app (op (U i))).hom
              (((η_φ.app O3.obj).val.app (op (V i))).hom
                ((μ3_P5.val.app (op (V i))).hom
                  (((η_e.app F123).val.app (op (Proj.basicOpen A (MvPolynomial.X i)))).hom
                    (σX F12 F1 (Proj.basicOpen A (MvPolynomial.X i))
                      (σX F1 F1 (Proj.basicOpen A (MvPolynomial.X i)) (σ1 i) (σ1 i))
                      (σ1 i))))) := by rw [ha, hb]
        _ = (eO3_h.inv.val.app (op (U i))).hom
              (((η_φ.app O3.obj).val.app (op (V i))).hom
                ((eO3.hom.val.app (op (V i))).hom
                  (((η_e.app F3).val.app (op (Proj.basicOpen A (MvPolynomial.X i)))).hom
                    (σ3 i)))) := by rw [hc]
        _ = e3_h i := rfl
    have hαinv : (θ.inv.val.app (op (U i))).hom (e123_tensor i) = u123 := by
      rw [← hα]
      have hc : (((θ.hom ≫ θ.inv).val.app (op (U i))).hom u123) =
          (θ.inv.val.app (op (U i))).hom ((θ.hom.val.app (op (U i))).hom u123) := rfl
      rw [← hc, Iso.hom_inv_id]
      simpa only [SheafOfModules.id_val, PresheafOfModules.id_app, ModuleCat.hom_id,
        LinearMap.id_apply]
    calc ((θ.inv ≫ μ3_h).val.app (op (U i))).hom (e123_tensor i)
        = (μ3_h.val.app (op (U i))).hom ((θ.inv.val.app (op (U i))).hom
            (e123_tensor i)) := rfl
      _ = e3_h i := by rw [hαinv]; exact hμ

end HodgeAtoms

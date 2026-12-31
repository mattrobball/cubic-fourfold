module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.hyperplane_powers_nonzero.intersection_number.hypersurface_gysin_class.twist_chern_class.projective_twist_cube.section_sheaf_correspondence.tensor_cube_section_sheaf
import HodgeAtoms.Nodes.scheme_tensor_mu_tmul_right
import HodgeAtoms.Nodes.«def».cubic_fourfold.fiber_identification.fiber_as_proj_quotient.universal_fiber_is_zero_locus.chart_ideal_eq_zero_scheme.module_tensor.api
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

public noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite MonoidalCategory
open scoped Manifold ContDiff TensorProduct

namespace HodgeAtoms

attribute [local instance] MvPolynomial.gradedAlgebra

/-- Parent-notation witnesses from `sectionSheafTensorCubeComparison`: scaled pure-tensor
formula, unscaled chart formula for `projectiveTwistChartAssembly`, and pointwise product
for `η_S`. The costly `hPure` conversion stays local to this proof. -/
theorem projectiveTwistScaledComparison :
    let A : ℕ → Submodule ℂ (MvPolynomial (Fin 6) ℂ) :=
      MvPolynomial.homogeneousSubmodule (Fin 6) ℂ
    let P5 : Over (Spec ↧ℂ) :=
      Over.mk (ProjectiveSpace.toBase (Fin 6) (Spec (CommRingCat.of ℂ)))
    ∀ (e : Proj A ≅ P5.left),
    let S_X := (Proj A).sheaf
    let F1 : (Proj A).Modules := Proj.twistingSheaf A 1
    let F12 : (Proj A).Modules := TauCeti.SheafOfModules.tensorProduct S_X F1 F1
    let F123 : (Proj A).Modules := TauCeti.SheafOfModules.tensorProduct S_X F12 F1
    let σX := fun (Q S' : (Proj A).Modules) (W : (Proj A).Opens)
        (s : Γ(Q, W)) (t : Γ(S', W)) =>
      ((((Q.tensorUnderlyingIso S').hom ≫
        (TauCeti.SheafOfModules.tensorProductIso S_X Q S').inv).val.app (op W)).hom
        (AlgebraicGeometry.Scheme.Modules.tmulRight Q t s) :
        Γ(TauCeti.SheafOfModules.tensorProduct S_X Q S', W))
    letI : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible (Proj A) F1 :=
      projectiveSpaceTwistInvertible 1
    let F1_inv : TauCeti.AlgebraicGeometry.InvertibleSheaf (Proj A) := ⟨F1, inferInstance⟩
    let O1 : TauCeti.AlgebraicGeometry.InvertibleSheaf P5.left :=
      (TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback e.inv).obj F1_inv
    let eO1 : (Scheme.Modules.pullback e.inv).obj F1 ≅ O1.obj :=
      eqToIso (TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback_obj_obj e.inv F1_inv).symm
    let O123 : P5.left.Modules := (Scheme.Modules.pullback e.inv).obj F123
    let η_e := (Scheme.Modules.pullbackPushforwardAdjunction e.inv).unit
    let L1 := generalAnalyticLineBundle P5 O1
    let I := 𝓘(ℂ, Fin 5 → ℂ)
    letI : SmoothOfRelativeDimension 5 P5.hom :=
      projective_space_smooth_relative_dimension 5
    letI : T2Space (ComplexPoint P5) := inferInstance
    letI : SecondCountableTopology (ComplexPoint P5) :=
      ChartedSpace.secondCountable_of_sigmaCompact (Fin 5 → ℂ) (ComplexPoint P5)
    letI : IsManifold I ω (ComplexPoint P5) := inferInstance
    letI : TopologicalSpace L1.TotalSpace := VectorBundleCore.toTopologicalSpace L1
    letI : L1.IsContMDiff I ω := (algebraicLineBundleCore_isHolomorphic P5 O1).1 5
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
    let S1 : SheafOfModules R_P := holomorphicSectionSheaf 5 (ComplexPoint P5) ℂ t1.I L1
    let S123 : SheafOfModules R_P :=
      holomorphicSectionSheaf 5 (ComplexPoint P5) ℂ (ComplexPoint P5) L123
    let S1_2 : SheafOfModules R_P := S1 ⊗ S1
    let S1_3 : SheafOfModules R_P := S1_2 ⊗ S1
    let incl : ∀ W : Opens (ComplexPoint P5), ContMDiffMap I I W (ComplexPoint P5) ω :=
      fun _ => ⟨Subtype.val, contMDiff_subtypeVal⟩
    letI : ∀ W : Opens (ComplexPoint P5), ContMDiffVectorBundle ω ℂ (⇑(incl W) *ᵖ L1.Fiber) I :=
      fun W => ContMDiffVectorBundle.pullback ℂ L1.Fiber _ (incl W)
    letI : ∀ W : Opens (ComplexPoint P5), ContMDiffVectorBundle ω ℂ (⇑(incl W) *ᵖ L123.Fiber) I :=
      fun W => ContMDiffVectorBundle.pullback ℂ L123.Fiber _ (incl W)
    let eval1 : ∀ W : Opens (ComplexPoint P5), S1.val.obj (op W) → W → ℂ :=
      fun _ s x => TauCeti.holomorphicSectionSheaf.toFun I ℂ L1.Fiber s x
    let eval123 : ∀ W : Opens (ComplexPoint P5), S123.val.obj (op W) → W → ℂ :=
      fun _ s x => TauCeti.holomorphicSectionSheaf.toFun I ℂ L123.Fiber s x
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
    let O123_h : SheafOfModules R_P := analytificationOfModule P5 5 O123
    let eO1_h : O1_h ≅ (SheafOfModules.pullback (F := Opens.map a) φ).obj O1.obj :=
      eqToIso (analytificationOfModule_eq_pullback_pointwiseEvaluation P5 5 O1.obj a rfl)
    let eO123_h : O123_h ≅ (SheafOfModules.pullback (F := Opens.map a) φ).obj O123 :=
      eqToIso (analytificationOfModule_eq_pullback_pointwiseEvaluation P5 5 O123 a rfl)
    let O1_h_2 : SheafOfModules R_P := O1_h ⊗ O1_h
    let O1_h_3 : SheafOfModules R_P := O1_h_2 ⊗ O1_h
    let η_φ := (SheafOfModules.pullbackPushforwardAdjunction (F := Opens.map a) φ).unit
    let σP := fun (Q S' : SheafOfModules R_P) (W : (Opens (ComplexPoint P5))ᵒᵖ)
        (x : (Q.val ⊗ S'.val).obj W) =>
      ((Functor.LaxMonoidal.μ (SheafOfModules.forget R_P) Q S').app W).hom x
    let V : Fin 6 → P5.left.Opens := fun i =>
      e.inv ⁻¹ᵁ Proj.basicOpen A (MvPolynomial.X i)
    let U : Fin 6 → Opens (ComplexPoint P5) := fun i => (Opens.map a).obj (V i)
    let σ1 : ∀ i : Fin 6, Γ(F1, Proj.basicOpen A (MvPolynomial.X i)) := fun i =>
      F1.presheaf.map (homOfLE le_top).op
        (AlgebraicGeometry.Proj.toTwistingSheaf A (j := 1) rfl ⊤ ⟨MvPolynomial.X i, MvPolynomial.isHomogeneous_X ℂ i⟩)
    let τ1 : ∀ i : Fin 6, Γ(O1.obj, V i) := fun i =>
      (eO1.hom.val.app (op (V i))).hom
        (((η_e.app F1).val.app (op (Proj.basicOpen A (MvPolynomial.X i)))).hom (σ1 i))
    let e1_h : ∀ i : Fin 6, O1_h.val.obj (op (U i)) := fun i =>
      (eO1_h.inv.val.app (op (U i))).hom (((η_φ.app O1.obj).val.app (op (V i))).hom (τ1 i))
    let e123_tensor : ∀ i : Fin 6, O1_h_3.val.obj (op (U i)) := fun i =>
      σP O1_h_2 O1_h (op (U i))
        (σP O1_h O1_h (op (U i)) (e1_h i ⊗ₜ e1_h i) ⊗ₜ e1_h i)
    ∀ (ι1 : O1_h ≅ S1),
      ∃ (α : O123_h ≅ O1_h_3) (η_S : S1_3 ≅ S123),
        (∀ (W : (Proj A).Opens) (s₁ s₂ s₃ : Γ(F1, W))
            (b : R_P.obj.obj (op ((Opens.map a).obj (e.inv ⁻¹ᵁ W)))),
          let W_P5 : P5.left.Opens := e.inv ⁻¹ᵁ W
          let W_an : Opens (ComplexPoint P5) := (Opens.map a).obj W_P5
          let u₁ : O1_h.val.obj (op W_an) :=
            (eO1_h.inv.val.app (op W_an)).hom
              (((η_φ.app O1.obj).val.app (op W_P5)).hom
                ((eO1.hom.val.app (op W_P5)).hom (((η_e.app F1).val.app (op W)).hom s₁)))
          let u₂ : O1_h.val.obj (op W_an) :=
            (eO1_h.inv.val.app (op W_an)).hom
              (((η_φ.app O1.obj).val.app (op W_P5)).hom
                ((eO1.hom.val.app (op W_P5)).hom (((η_e.app F1).val.app (op W)).hom s₂)))
          let u₃ : O1_h.val.obj (op W_an) :=
            (eO1_h.inv.val.app (op W_an)).hom
              (((η_φ.app O1.obj).val.app (op W_P5)).hom
                ((eO1.hom.val.app (op W_P5)).hom (((η_e.app F1).val.app (op W)).hom s₃)))
          let u₁₂₃ : O123_h.val.obj (op W_an) :=
            (eO123_h.inv.val.app (op W_an)).hom
              (((η_φ.app O123).val.app (op W_P5)).hom
                (((η_e.app F123).val.app (op W)).hom
                  (σX F12 F1 W (σX F1 F1 W s₁ s₂) s₃)))
          (α.hom.val.app (op W_an)).hom (b • u₁₂₃) =
            σP O1_h_2 O1_h (op W_an)
              (σP O1_h O1_h (op W_an) (u₁ ⊗ₜ u₂) ⊗ₜ (b • u₃))) ∧
        (∀ i : Fin 6,
          let u123 : O123_h.val.obj (op (U i)) :=
            (eO123_h.inv.val.app (op (U i))).hom
              (((η_φ.app O123).val.app (op (V i))).hom
                (((η_e.app F123).val.app (op (Proj.basicOpen A (MvPolynomial.X i)))).hom
                  (σX F12 F1 (Proj.basicOpen A (MvPolynomial.X i))
                    (σX F1 F1 (Proj.basicOpen A (MvPolynomial.X i)) (σ1 i) (σ1 i)) (σ1 i))))
          (α.hom.val.app (op (U i))).hom u123 = e123_tensor i) ∧
        (∀ (W : Opens (ComplexPoint P5)) (s₁ s₂ s₃ : S1.val.obj (op W)) (x : W),
          eval123 W
            ((η_S.hom.val.app (op W)).hom
              (σP S1_2 S1 (op W) (σP S1 S1 (op W) (s₁ ⊗ₜ s₂) ⊗ₜ s₃))) x =
            (eval1 W s₁ x * eval1 W s₂ x) * eval1 W s₃ x) := by
  intro A P5 e S_X F1 F12 F123 σX F1_inv O1 eO1 O123 η_e L1 I toScalar L12 L123 H_P R_P t1
    S1 S123 S1_2 S1_3 incl eval1 eval123 a φ O1_h O123_h eO1_h eO123_h O1_h_2 O1_h_3 η_φ σP
    V U σ1 τ1 e1_h e123_tensor ι1
  obtain ⟨α, η_S, η, hPure, hEta, hEval⟩ := sectionSheafTensorCubeComparison e ι1
  have hpure : ∀ (W : (Proj A).Opens) (s₁ s₂ s₃ : Γ(F1, W)),
      (α.hom.val.app (op ((Opens.map a).obj (e.inv ⁻¹ᵁ W)))).hom
          ((eO123_h.inv.val.app (op ((Opens.map a).obj (e.inv ⁻¹ᵁ W)))).hom
            (((η_φ.app O123).val.app (op (e.inv ⁻¹ᵁ W))).hom
              (((η_e.app F123).val.app (op W)).hom
                (σX F12 F1 W (σX F1 F1 W s₁ s₂) s₃)))) =
        σP O1_h_2 O1_h (op ((Opens.map a).obj (e.inv ⁻¹ᵁ W)))
          (σP O1_h O1_h (op ((Opens.map a).obj (e.inv ⁻¹ᵁ W)))
            (((eO1_h.inv.val.app (op ((Opens.map a).obj (e.inv ⁻¹ᵁ W)))).hom
                (((η_φ.app O1.obj).val.app (op (e.inv ⁻¹ᵁ W))).hom
                  ((eO1.hom.val.app (op (e.inv ⁻¹ᵁ W))).hom
                    (((η_e.app F1).val.app (op W)).hom s₁)))) ⊗ₜ
              ((eO1_h.inv.val.app (op ((Opens.map a).obj (e.inv ⁻¹ᵁ W)))).hom
                (((η_φ.app O1.obj).val.app (op (e.inv ⁻¹ᵁ W))).hom
                  ((eO1.hom.val.app (op (e.inv ⁻¹ᵁ W))).hom
                    (((η_e.app F1).val.app (op W)).hom s₂))))) ⊗ₜ
            ((eO1_h.inv.val.app (op ((Opens.map a).obj (e.inv ⁻¹ᵁ W)))).hom
              (((η_φ.app O1.obj).val.app (op (e.inv ⁻¹ᵁ W))).hom
                ((eO1.hom.val.app (op (e.inv ⁻¹ᵁ W))).hom
                  (((η_e.app F1).val.app (op W)).hom s₃))))) := by
    intro W s₁ s₂ s₃
    have hp0 := hPure W s₁ s₂ s₃
    dsimp only at hp0
    dsimp only [σX]
    rw [← schemeTensorMu_tmulRight (Proj A) F12 F1 W ((((F1.tensorUnderlyingIso F1).hom ≫ (TauCeti.SheafOfModules.tensorProductIso (Proj A).sheaf F1 F1).inv).val.app (op W)).hom (AlgebraicGeometry.Scheme.Modules.tmulRight F1 s₂ s₁)) s₃, ← schemeTensorMu_tmulRight (Proj A) F1 F1 W s₁ s₂]
    exact hp0
  refine ⟨α, η_S, ?_, ?_, fun W => (hEval W).1⟩
  · intro W s₁ s₂ s₃ b
    let W_an : Opens (ComplexPoint P5) := (Opens.map a).obj (e.inv ⁻¹ᵁ W)
    let u₁ : O1_h.val.obj (op W_an) :=
      (eO1_h.inv.val.app (op W_an)).hom
        (((η_φ.app O1.obj).val.app (op (e.inv ⁻¹ᵁ W))).hom
          ((eO1.hom.val.app (op (e.inv ⁻¹ᵁ W))).hom (((η_e.app F1).val.app (op W)).hom s₁)))
    let u₂ : O1_h.val.obj (op W_an) :=
      (eO1_h.inv.val.app (op W_an)).hom
        (((η_φ.app O1.obj).val.app (op (e.inv ⁻¹ᵁ W))).hom
          ((eO1.hom.val.app (op (e.inv ⁻¹ᵁ W))).hom (((η_e.app F1).val.app (op W)).hom s₂)))
    let u₃ : O1_h.val.obj (op W_an) :=
      (eO1_h.inv.val.app (op W_an)).hom
        (((η_φ.app O1.obj).val.app (op (e.inv ⁻¹ᵁ W))).hom
          ((eO1.hom.val.app (op (e.inv ⁻¹ᵁ W))).hom (((η_e.app F1).val.app (op W)).hom s₃)))
    let u₁₂₃ : O123_h.val.obj (op W_an) :=
      (eO123_h.inv.val.app (op W_an)).hom
        (((η_φ.app O123).val.app (op (e.inv ⁻¹ᵁ W))).hom
          (((η_e.app F123).val.app (op W)).hom
            (σX F12 F1 W (σX F1 F1 W s₁ s₂) s₃)))
    have hScaled : (α.hom.val.app (op W_an)).hom (b • u₁₂₃) =
        σP O1_h_2 O1_h (op W_an)
          (σP O1_h O1_h (op W_an) (u₁ ⊗ₜ u₂) ⊗ₜ (b • u₃)) := by
      let q : O1_h_2.val.obj (op W_an) := σP O1_h O1_h (op W_an) (u₁ ⊗ₜ u₂)
      let b' : H_P.obj.obj (op W_an) := b
      let x : ((SheafOfModules.forget R_P).obj O1_h_2 ⊗
          (SheafOfModules.forget R_P).obj O1_h).obj (op W_an) :=
        q ⊗ₜ[H_P.obj.obj (op W_an)] u₃
      let T := ((Functor.LaxMonoidal.μ (SheafOfModules.forget R_P) O1_h_2 O1_h).app
        (op W_an)).hom
      have h0 : (α.hom.val.app (op W_an)).hom u₁₂₃ = T x := by
        dsimp only [σP, T, x, q]
        exact hpure W s₁ s₂ s₃
      have h1 : (α.hom.val.app (op W_an)).hom (b • u₁₂₃) =
          b • (α.hom.val.app (op W_an)).hom u₁₂₃ :=
        (α.hom.val.app (op W_an)).hom.map_smul b u₁₂₃
      have h2 : b • (α.hom.val.app (op W_an)).hom u₁₂₃ = b • T x :=
        congrArg (fun z => b • z) h0
      have h3 : T (b • x) = b • T x := T.map_smul b x
      have h4 : T (q ⊗ₜ[H_P.obj.obj (op W_an)] (b' • u₃)) = T (b • x) :=
        congrArg T (TensorProduct.tmul_smul (R := H_P.obj.obj (op W_an)) b' q u₃)
      dsimp only [σP]
      exact (h1.trans h2).trans (h3.symm.trans h4.symm)
    exact hScaled
  · intro i
    exact hpure (Proj.basicOpen A (MvPolynomial.X i)) (σ1 i) (σ1 i) (σ1 i)

end HodgeAtoms

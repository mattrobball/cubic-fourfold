module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.hyperplane_powers_nonzero.intersection_number.projective_space_degree.hyperplane_restriction.projective_space_smooth_relative_dimension
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.algebraic_line_bundle_core_is_holomorphic
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.functorial_line_bundle_analytification.carrier
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.transition_class_tensor_laws
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.ProjectiveHausdorff
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.curve_classes.pic_hyperplane.projective_space_picard_public.projectiveSpaceTwistInvertible
public import Mathlib.Data.Finsupp.Interval
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Monoidal
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.hyperplane_powers_nonzero.intersection_number.hypersurface_gysin_class.twist_chern_class.projective_twist_cube.section_sheaf_correspondence.tensor_cube_section_sheaf.section_tensor_multiplication
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.hyperplane_powers_nonzero.intersection_number.hypersurface_gysin_class.twist_chern_class.projective_twist_cube.section_sheaf_correspondence.tensor_cube_section_sheaf.section_tensor_multiplication_iso
import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Pullback.Stalk
import TauCeti.AlgebraicGeometry.Modules.Pullback.Basic
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.hyperplane_powers_nonzero.intersection_number.hypersurface_gysin_class.twist_chern_class.projective_twist_cube.section_sheaf_correspondence.tensor_cube_section_sheaf.double_pullback_tensor_iso

public noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite MonoidalCategory
open scoped Manifold ContDiff TensorProduct

namespace HodgeAtoms

attribute [local instance] MvPolynomial.gradedAlgebra

/-- With R = ℂ[x₀,…,x₅], X = Proj R = ℙ⁵_ℂ, P₅ = ℙ⁵_ℂ, P = Xʰ, F₁ = O_X(1), F₁₂₃ = F₁⊗F₁⊗F₁,
for any isomorphism e : Proj R ≅ P₅ with O₁, O₁₂₃ transported from F₁, F₁₂₃ along e, L₁ from O₁,
L₁₂₃ = L₁⊗L₁⊗L₁, S₁ = O_P(L₁), S₁₂₃ = O_P(L₁₂₃), S₁_3 = S₁⊗S₁⊗S₁, O₁_h = O₁ʰ, O₁₂₃_h = O₁₂₃ʰ,
O₁_h_3 = O₁_h⊗O₁_h⊗O₁_h: given any ι₁ : O₁_h ≅ S₁, there are α : O₁₂₃_h ≅ O₁_h_3,
η_S : S₁_3 ≅ S₁₂₃ and η : O₁_h_3 ≅ S₁₂₃ with α sending the analytified triple tensor of F₁-sections
to the tensor of their analytifications, η = ((ι₁⊗ι₁)⊗ι₁) ≫ η_S, and for every analytic open W and
x in W, eval_{S₁₂₃}(η_S(σ_P(s₁⊗s₂⊗s₃)))(x) = eval_{S₁}(s₁)(x)·eval_{S₁}(s₂)(x)·eval_{S₁}(s₃)(x)
and the analogous formula via η and ι₁. -/
@[blueprint "ROOT.low_degree_hodge_classes.hyperplane_powers_nonzero.intersection_number.hypersurface_gysin_class.twist_chern_class.projective_twist_cube.section_sheaf_correspondence.tensor_cube_section_sheaf"]
theorem sectionSheafTensorCubeComparison :
    let A : ℕ → Submodule ℂ (MvPolynomial (Fin 6) ℂ) :=
      MvPolynomial.homogeneousSubmodule (Fin 6) ℂ
    let P5 : Over (Spec ↧ℂ) :=
      Over.mk (ProjectiveSpace.toBase (Fin 6) (Spec (CommRingCat.of ℂ)))
    ∀ (e : Proj A ≅ P5.left),
    let S_X := (Proj A).sheaf
    let R_X := TauCeti.SheafOfModules.ringCatSheaf S_X
    letI : MonoidalCategory (SheafOfModules R_X) := inferInstance
    letI : MonoidalCategory (PresheafOfModules R_X.obj) := inferInstance
    letI : (SheafOfModules.forget R_X).LaxMonoidal :=
      TauCeti.SheafOfModules.forgetLaxMonoidal S_X
    let F1 : (Proj A).Modules := Proj.twistingSheaf A 1
    let F12 : (Proj A).Modules := TauCeti.SheafOfModules.tensorProduct S_X F1 F1
    let F123 : (Proj A).Modules := TauCeti.SheafOfModules.tensorProduct S_X F12 F1
    let σX := fun (Q S' : (Proj A).Modules)
        (W : (Opens (Proj A))ᵒᵖ) (x : (Q.val ⊗ S'.val).obj W) =>
      (((Q.tensorUnderlyingIso S').hom ≫
        (TauCeti.SheafOfModules.tensorProductIso S_X Q S').inv).val.app W).hom
          (((Functor.LaxMonoidal.μ (SheafOfModules.forget R_X) Q S').app W).hom x)
    letI : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible (Proj A) F1 :=
      projectiveSpaceTwistInvertible 1
    let O1 : TauCeti.AlgebraicGeometry.InvertibleSheaf P5.left :=
      ⟨(Scheme.Modules.pullback e.inv).obj F1, inferInstance⟩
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
    let R_P_comm := TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin 5 → ℂ) (ComplexPoint P5)
    let R_P := TauCeti.SheafOfModules.ringCatSheaf R_P_comm
    letI : MonoidalCategory (SheafOfModules R_P) := inferInstance
    letI : MonoidalCategory (PresheafOfModules R_P.obj) := inferInstance
    letI : (SheafOfModules.forget R_P).LaxMonoidal :=
      TauCeti.SheafOfModules.forgetLaxMonoidal R_P_comm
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
      fun W s x => TauCeti.holomorphicSectionSheaf.toFun I ℂ L1.Fiber s x
    let eval123 : ∀ W : Opens (ComplexPoint P5), S123.val.obj (op W) → W → ℂ :=
      fun W s x => TauCeti.holomorphicSectionSheaf.toFun I ℂ L123.Fiber s x
    -- the analytic point map P → X (complex points to Zariski points) and analytification pullback
    let a : TopCat.of (ComplexPoint P5) ⟶ P5.left.toTopCat :=
      TopCat.ofHom ⟨Point.underlying, ComplexPoint.continuous_underlying_to_zariski P5⟩
    letI : (Opens.map a).IsContinuous
        (Opens.grothendieckTopology P5.left)
        (Opens.grothendieckTopology (ComplexPoint P5)) :=
      Functor.isContinuous_of_coverPreserving
        (compatiblePreserving_opens_map a) (coverPreserving_opens_map a)
    let φ := pointwiseEvaluationRingSheafMorphism P5 5 a rfl
    letI : (PresheafOfModules.pushforward (F := Opens.map a) φ.hom).IsRightAdjoint :=
      PresheafOfModules.instIsRightAdjointPushforward (F := Opens.map a) φ.hom
    letI : (SheafOfModules.pushforward (F := Opens.map a) φ).IsRightAdjoint :=
      SheafOfModules.instIsRightAdjointPushforward (F := Opens.map a) φ
    let O1_h : SheafOfModules R_P := analytificationOfModule P5 5 O1.obj
    let O123_h : SheafOfModules R_P := analytificationOfModule P5 5 O123
    let O1_h_2 : SheafOfModules R_P := O1_h ⊗ O1_h
    let O1_h_3 : SheafOfModules R_P := O1_h_2 ⊗ O1_h
    let η_φ := (SheafOfModules.pullbackPushforwardAdjunction (F := Opens.map a) φ).unit
    let hO1_h : O1_h = (SheafOfModules.pullback (F := Opens.map a) φ).obj O1.obj :=
      analytificationOfModule_eq_pullback_pointwiseEvaluation P5 5 O1.obj a rfl
    let hO123_h : O123_h = (SheafOfModules.pullback (F := Opens.map a) φ).obj O123 :=
      analytificationOfModule_eq_pullback_pointwiseEvaluation P5 5 O123 a rfl
    let σP := fun (Q S' : SheafOfModules R_P) (W : (Opens (ComplexPoint P5))ᵒᵖ)
        (x : (Q.val ⊗ S'.val).obj W) =>
      ((Functor.LaxMonoidal.μ (SheafOfModules.forget R_P) Q S').app W).hom x

    ∀ (ι1 : O1_h ≅ S1),
      ∃ (α : O123_h ≅ O1_h_3) (η_S : S1_3 ≅ S123)
          (η : O1_h_3 ≅ S123),
        (∀ (W : (Proj A).Opens) (s₁ s₂ s₃ : Γ(F1, W)),
          let W_P5 : P5.left.Opens := e.inv ⁻¹ᵁ W
          let W_an : Opens (ComplexPoint P5) := (Opens.map a).obj W_P5
          let u₁ : O1_h.val.obj (op W_an) :=
            ((eqToHom hO1_h.symm).val.app (op W_an)).hom
              (((η_φ.app O1.obj).val.app (op W_P5)).hom
                (((η_e.app F1).val.app (op W)).hom s₁))
          let u₂ : O1_h.val.obj (op W_an) :=
            ((eqToHom hO1_h.symm).val.app (op W_an)).hom
              (((η_φ.app O1.obj).val.app (op W_P5)).hom
                (((η_e.app F1).val.app (op W)).hom s₂))
          let u₃ : O1_h.val.obj (op W_an) :=
            ((eqToHom hO1_h.symm).val.app (op W_an)).hom
              (((η_φ.app O1.obj).val.app (op W_P5)).hom
                (((η_e.app F1).val.app (op W)).hom s₃))
          let u₁₂₃ : O123_h.val.obj (op W_an) :=
            ((eqToHom hO123_h.symm).val.app (op W_an)).hom
              (((η_φ.app O123).val.app (op W_P5)).hom
                (((η_e.app F123).val.app (op W)).hom
                  (σX F12 F1 (op W) (σX F1 F1 (op W) (s₁ ⊗ₜ s₂) ⊗ₜ s₃))))
          (α.hom.val.app (op W_an)).hom u₁₂₃ =
            σP O1_h_2 O1_h (op W_an)
              (σP O1_h O1_h (op W_an) (u₁ ⊗ₜ u₂) ⊗ₜ u₃)) ∧
        η.hom = ((ι1.hom ⊗ₘ ι1.hom) ⊗ₘ ι1.hom) ≫ η_S.hom ∧
        (∀ (W : Opens (ComplexPoint P5)),
          (∀ (s₁ s₂ s₃ : S1.val.obj (op W)) (x : W),
            eval123 W
              ((η_S.hom.val.app (op W)).hom
                (σP S1_2 S1 (op W) (σP S1 S1 (op W) (s₁ ⊗ₜ s₂) ⊗ₜ s₃))) x =
              (eval1 W s₁ x * eval1 W s₂ x) * eval1 W s₃ x) ∧
          (∀ (a₁ a₂ a₃ : O1_h.val.obj (op W)) (x : W),
            eval123 W
              ((η.hom.val.app (op W)).hom
                (σP O1_h_2 O1_h (op W) (σP O1_h O1_h (op W) (a₁ ⊗ₜ a₂) ⊗ₜ a₃))) x =
              (eval1 W ((ι1.hom.val.app (op W)).hom a₁) x *
                eval1 W ((ι1.hom.val.app (op W)).hom a₂) x) *
                eval1 W ((ι1.hom.val.app (op W)).hom a₃) x)) := by
  intro A P5 e S_X R_X F1 F12 F123 σX O1 O123 η_e L1 I toScalar L12 L123
    R_P_comm R_P t1 S1 S123 S1_2 S1_3 incl eval1 eval123 a φ O1_h O123_h O1_h_2 O1_h_3
    η_φ hO1_h hO123_h σP ι1
  have hnat : ∀ {X Y X' Y' : SheafOfModules R_P} (f : X ⟶ X') (g : Y ⟶ Y')
      (W : Opens (ComplexPoint P5)) (x : X.val.obj (op W)) (y : Y.val.obj (op W)),
      (((f ⊗ₘ g).val.app (op W)).hom
        (((Functor.LaxMonoidal.μ (SheafOfModules.forget R_P) X Y).app (op W)).hom (x ⊗ₜ y)))
      = ((Functor.LaxMonoidal.μ (SheafOfModules.forget R_P) X' Y').app (op W)).hom
        (((f.val.app (op W)).hom x) ⊗ₜ ((g.val.app (op W)).hom y)) := by
    intro X Y X' Y' f g W x y
    exact congrArg (fun k => (k.app (op W)).hom (x ⊗ₜ y))
      (Functor.LaxMonoidal.μ_natural (SheafOfModules.forget R_P) f g).symm
  letI : SmoothOfRelativeDimension 5 P5.hom :=
    projective_space_smooth_relative_dimension 5
  letI : T2Space (ComplexPoint P5) := inferInstance
  letI : SecondCountableTopology (ComplexPoint P5) :=
    ChartedSpace.secondCountable_of_sigmaCompact (Fin 5 → ℂ) (ComplexPoint P5)
  letI : IsManifold I ω (ComplexPoint P5) := inferInstance
  letI : TopologicalSpace L1.TotalSpace := VectorBundleCore.toTopologicalSpace L1
  letI : L1.IsContMDiff I ω := (algebraicLineBundleCore_isHolomorphic P5 O1).1 5
  letI : TopologicalSpace L12.TotalSpace := VectorBundleCore.toTopologicalSpace L12
  letI : L12.IsContMDiff I ω := tensorLineBundleCore_isHolomorphic
    (X := ComplexPoint P5) (d := 5) L1.Fiber L1.Fiber
  obtain ⟨m11, h11⟩ := exists_sectionTensorMultiplication (d := 5) (M := ComplexPoint P5) L1 L1
  obtain ⟨m21, h21⟩ := exists_sectionTensorMultiplication (d := 5) (M := ComplexPoint P5) L12 L1
  haveI : IsIso m11 :=
    sectionTensorMultiplication_isIso (d := 5) (M := ComplexPoint P5) L1 L1 m11 h11
  haveI : IsIso m21 :=
    sectionTensorMultiplication_isIso (d := 5) (M := ComplexPoint P5) L12 L1 m21 h21
  let S12 : SheafOfModules R_P :=
    holomorphicSectionSheaf 5 (ComplexPoint P5) ℂ (ComplexPoint P5) L12
  let η_S := (asIso m11 ⊗ᵢ Iso.refl S1) ≪≫ asIso m21
  let η : O1_h_3 ≅ S123 := ((ι1 ⊗ᵢ ι1) ⊗ᵢ ι1) ≪≫ η_S
  have hηS_eval : ∀ (W : Opens (ComplexPoint P5))
      (s₁ s₂ s₃ : S1.val.obj (op W)) (x : W),
      eval123 W
        ((η_S.hom.val.app (op W)).hom
          (σP S1_2 S1 (op W) (σP S1 S1 (op W) (s₁ ⊗ₜ s₂) ⊗ₜ s₃))) x =
        (eval1 W s₁ x * eval1 W s₂ x) * eval1 W s₃ x := by
    intro W s₁ s₂ s₃ x
    have hstep : ((m11 ⊗ₘ 𝟙 S1).val.app (op W)).hom
        (σP S1_2 S1 (op W) (σP S1 S1 (op W) (s₁ ⊗ₜ s₂) ⊗ₜ s₃))
      = σP S12 S1 (op W)
          ((((m11.val.app (op W)).hom (σP S1 S1 (op W) (s₁ ⊗ₜ s₂))) ⊗ₜ s₃)) :=
      hnat m11 (𝟙 S1) W _ s₃
    show eval123 W ((m21.val.app (op W)).hom (((m11 ⊗ₘ 𝟙 S1).val.app (op W)).hom
      (σP S1_2 S1 (op W) (σP S1 S1 (op W) (s₁ ⊗ₜ s₂) ⊗ₜ s₃)))) x = _
    rw [hstep]
    exact (h21 W ((m11.val.app (op W)).hom (σP S1 S1 (op W) (s₁ ⊗ₜ s₂))) s₃ x).trans
      (congrArg (· * eval1 W s₃ x) (h11 W s₁ s₂ x))
  have hη_eval : ∀ (W : Opens (ComplexPoint P5))
      (a₁ a₂ a₃ : O1_h.val.obj (op W)) (x : W),
      eval123 W
        ((η.hom.val.app (op W)).hom
          (σP O1_h_2 O1_h (op W) (σP O1_h O1_h (op W) (a₁ ⊗ₜ a₂) ⊗ₜ a₃))) x =
        (eval1 W ((ι1.hom.val.app (op W)).hom a₁) x *
          eval1 W ((ι1.hom.val.app (op W)).hom a₂) x) *
          eval1 W ((ι1.hom.val.app (op W)).hom a₃) x := by
    intro W a₁ a₂ a₃ x
    have houter : (((ι1.hom ⊗ₘ ι1.hom) ⊗ₘ ι1.hom).val.app (op W)).hom
        (σP O1_h_2 O1_h (op W) (σP O1_h O1_h (op W) (a₁ ⊗ₜ a₂) ⊗ₜ a₃))
      = σP S1_2 S1 (op W)
          ((((ι1.hom ⊗ₘ ι1.hom).val.app (op W)).hom
            (σP O1_h O1_h (op W) (a₁ ⊗ₜ a₂))) ⊗ₜ
            ((ι1.hom.val.app (op W)).hom a₃)) :=
      hnat _ ι1.hom W _ a₃
    have hinner : ((ι1.hom ⊗ₘ ι1.hom).val.app (op W)).hom
        (σP O1_h O1_h (op W) (a₁ ⊗ₜ a₂))
      = σP S1 S1 (op W)
          (((ι1.hom.val.app (op W)).hom a₁) ⊗ₜ ((ι1.hom.val.app (op W)).hom a₂)) :=
      hnat ι1.hom ι1.hom W a₁ a₂
    show eval123 W ((η_S.hom.val.app (op W)).hom
      ((((ι1.hom ⊗ₘ ι1.hom) ⊗ₘ ι1.hom).val.app (op W)).hom
        (σP O1_h_2 O1_h (op W) (σP O1_h O1_h (op W) (a₁ ⊗ₜ a₂) ⊗ₜ a₃)))) x = _
    rw [houter, hinner]
    exact hηS_eval W _ _ _ x
  letI : (Opens.map a).IsContinuous
      (Opens.grothendieckTopology P5.left)
      (Opens.grothendieckTopology (ComplexPoint P5)) :=
    Functor.isContinuous_of_coverPreserving
      (compatiblePreserving_opens_map a) (coverPreserving_opens_map a)
  letI : (PresheafOfModules.pushforward (F := Opens.map a) φ.hom).IsRightAdjoint :=
    PresheafOfModules.instIsRightAdjointPushforward (F := Opens.map a) φ.hom
  letI : (SheafOfModules.pushforward (F := Opens.map a) φ).IsRightAdjoint :=
    SheafOfModules.instIsRightAdjointPushforward (F := Opens.map a) φ
  obtain ⟨c11, hc11⟩ := doublePullbackTensorIso_sections e.inv F1 F1 a φ
  obtain ⟨c21, hc21⟩ := doublePullbackTensorIso_sections e.inv F12 F1 a φ
  let k : (SheafOfModules.pullback (F := Opens.map a) φ).obj
        ((Scheme.Modules.pullback e.inv).obj F1) ≅ O1_h :=
    eqToIso hO1_h.symm
  let j : O123_h ≅ (SheafOfModules.pullback (F := Opens.map a) φ).obj
        ((Scheme.Modules.pullback e.inv).obj F123) :=
    eqToIso hO123_h
  let α : O123_h ≅ O1_h_3 := j ≪≫ c21 ≪≫ ((c11 ≪≫ (k ⊗ᵢ k)) ⊗ᵢ k)
  refine ⟨α, η_S, η, ?_, ?_, ?_⟩
  · intro W s₁ s₂ s₃ W_P5 W_an u₁ u₂ u₃ u₁₂₃
    let ν1 : ((SheafOfModules.pullback (F := Opens.map a) φ).obj
        ((Scheme.Modules.pullback e.inv).obj F1)).val.obj (op W_an) :=
      ((η_φ.app O1.obj).val.app (op W_P5)).hom
        (((η_e.app F1).val.app (op W)).hom s₁)
    let ν2 : ((SheafOfModules.pullback (F := Opens.map a) φ).obj
        ((Scheme.Modules.pullback e.inv).obj F1)).val.obj (op W_an) :=
      ((η_φ.app O1.obj).val.app (op W_P5)).hom
        (((η_e.app F1).val.app (op W)).hom s₂)
    let ν3 : ((SheafOfModules.pullback (F := Opens.map a) φ).obj
        ((Scheme.Modules.pullback e.inv).obj F1)).val.obj (op W_an) :=
      ((η_φ.app O1.obj).val.app (op W_P5)).hom
        (((η_e.app F1).val.app (op W)).hom s₃)
    let ν12 : ((SheafOfModules.pullback (F := Opens.map a) φ).obj
        ((Scheme.Modules.pullback e.inv).obj F12)).val.obj (op W_an) :=
      ((η_φ.app ((Scheme.Modules.pullback e.inv).obj F12)).val.app (op W_P5)).hom
        (((η_e.app F12).val.app (op W)).hom (σX F1 F1 (op W) (s₁ ⊗ₜ s₂)))
    let ν123 : ((SheafOfModules.pullback (F := Opens.map a) φ).obj
        ((Scheme.Modules.pullback e.inv).obj F123)).val.obj (op W_an) :=
      ((η_φ.app O123).val.app (op W_P5)).hom
        (((η_e.app F123).val.app (op W)).hom
          (σX F12 F1 (op W) (σX F1 F1 (op W) (s₁ ⊗ₜ s₂) ⊗ₜ s₃)))
    have hj : (j.hom.val.app (op W_an)).hom u₁₂₃ = ν123 := by
      have h := congrArg (fun k' => (k'.val.app (op W_an)).hom ν123) j.inv_hom_id
      exact h
    have h21step : (c21.hom.val.app (op W_an)).hom ν123
        = σP _ _ (op W_an) (ν12 ⊗ₜ ν3) :=
      hc21 W (σX F1 F1 (op W) (s₁ ⊗ₜ s₂)) s₃
    have h11step : (c11.hom.val.app (op W_an)).hom ν12
        = σP _ _ (op W_an) (ν1 ⊗ₜ ν2) :=
      hc11 W s₁ s₂
    have hinnerstep : (((c11 ≪≫ (k ⊗ᵢ k)).hom).val.app (op W_an)).hom ν12
        = σP _ _ (op W_an)
          (((k.hom.val.app (op W_an)).hom ν1) ⊗ₜ ((k.hom.val.app (op W_an)).hom ν2)) :=
      (congrArg (fun z => ((k.hom ⊗ₘ k.hom).val.app (op W_an)).hom z) h11step).trans
        (hnat k.hom k.hom W_an _ _)
    have houterstep : ((((c11 ≪≫ (k ⊗ᵢ k)) ⊗ᵢ k).hom).val.app (op W_an)).hom
        (σP _ _ (op W_an) (ν12 ⊗ₜ ν3))
        = σP _ _ (op W_an)
          (((((c11 ≪≫ (k ⊗ᵢ k)).hom).val.app (op W_an)).hom ν12) ⊗ₜ
            ((k.hom.val.app (op W_an)).hom ν3)) :=
      hnat _ k.hom W_an _ _
    show ((((c11 ≪≫ (k ⊗ᵢ k)) ⊗ᵢ k).hom.val.app (op W_an)).hom
        ((c21.hom.val.app (op W_an)).hom ((j.hom.val.app (op W_an)).hom u₁₂₃))) = _
    rw [hj, h21step, houterstep, hinnerstep]
    rfl
  · rfl
  · intro W
    exact ⟨fun s₁ s₂ s₃ x => hηS_eval W s₁ s₂ s₃ x,
      fun a₁ a₂ a₃ x => hη_eval W a₁ a₂ a₃ x⟩

end HodgeAtoms

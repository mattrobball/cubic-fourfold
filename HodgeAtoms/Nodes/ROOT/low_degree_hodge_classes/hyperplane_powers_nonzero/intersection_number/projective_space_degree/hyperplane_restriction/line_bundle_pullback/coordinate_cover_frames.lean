module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.hyperplane_powers_nonzero.intersection_number.projective_space_degree.hyperplane_restriction.line_bundle_pullback.standard_cocycle
public import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.hyperplane_powers_nonzero.intersection_number.projective_space_degree.hyperplane_restriction.projective_space_smooth_relative_dimension
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.tate_twist_same_action.twist_invarianceChild4_public.projectiveSpace_fin_isIntegral
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.functorial_line_bundle_analytification.invertible_pullback_holomorphic_line_bundle
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.functorial_line_bundle_analytification.pointwise_evaluation_sheaf_morphism
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.exponential_chern_class.line_bundle_class
public import HodgeAtoms.Nodes.«def».cech_to_sheaf_cohomology_comparison
public import Oka.AlgebraicGeometry.ProjectiveSpace.Basic
public import TauCeti.AlgebraicGeometry.LineBundle.Pullback
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Polynomial.CoordinateSection
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Basic

@[expose] public section

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite Bundle HomologicalComplex
open scoped Manifold ContDiff

namespace HodgeAtoms

/-- On the standard cover, the frames of the analytified twisting sheaf have the coordinate
ratios as transition functions, and the ratio cocycle represents the frame-extension class. -/
@[blueprint "coordinate_cover_frames"]
theorem coordinate_cover_frames (m : ℕ) :
    let 𝒜 : ℕ → Submodule (ULift ℤ) (MvPolynomial (Fin (m + 1)) (ULift ℤ)) :=
      fun d => MvPolynomial.homogeneousSubmodule (Fin (m + 1)) (ULift ℤ) d
    letI : GradedRing 𝒜 := MvPolynomial.gradedAlgebra
    let Y : Over (Spec ↧ℂ) :=
      Over.mk (ProjectiveSpace.toBase (Fin (m + 1)) (Spec (CommRingCat.of ℂ)))
    letI : SmoothOfRelativeDimension m Y.hom := projective_space_smooth_relative_dimension m
    let P : Type := ComplexPoint Y
    let X : TopCat.{0} := TopCat.of P
    let a : X ⟶ Y.left.toTopCat :=
      TopCat.ofHom ⟨Point.underlying, ComplexPoint.continuous_underlying_to_zariski Y⟩
    letI : (Opens.map a).IsContinuous
        (Opens.grothendieckTopology Y.left)
        (Opens.grothendieckTopology P) :=
      Functor.isContinuous_of_coverPreserving
        (compatiblePreserving_opens_map a) (coverPreserving_opens_map a)
    let O := TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin m → ℂ) P
    let Ostar := (CategoryTheory.Sheaf.additiveUnitsFunctor _).obj (TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin m → ℂ) P)
    let φ : Y.left.ringCatSheaf ⟶
        ((Opens.map a).sheafPushforwardContinuous RingCat
          (Opens.grothendieckTopology Y.left)
          (Opens.grothendieckTopology P)).obj
          ((sheafCompose _ (forget₂ CommRingCat RingCat)).obj O) :=
      pointwiseEvaluationRingSheafMorphism Y m a rfl
    letI : (PresheafOfModules.pushforward φ.hom).IsRightAdjoint :=
      PresheafOfModules.instIsRightAdjointPushforward _
    letI : (SheafOfModules.pushforward φ).IsRightAdjoint :=
      SheafOfModules.instIsRightAdjointPushforward φ
    let projMap : Y.left ⟶ Proj 𝒜 :=
      Limits.pullback.snd (Limits.terminal.from (Spec (CommRingCat.of ℂ)))
        (Limits.terminal.from (Proj 𝒜))
    let U_proj (i : Fin (m + 1)) : (Proj 𝒜).Opens :=
      Proj.basicOpen 𝒜 (MvPolynomial.X i)
    let U_alg (i : Fin (m + 1)) : Y.left.Opens :=
      projMap ⁻¹ᵁ U_proj i
    let U (i : Fin (m + 1)) : TopologicalSpace.Opens X :=
      (Opens.map a).obj (U_alg i)
    let O1_proj : (Proj 𝒜).Modules := Proj.twistingSheaf 𝒜 1
    let O1_alg : Y.left.Modules := (Scheme.Modules.pullback projMap).obj O1_proj
    have hproj : «def.projective_variety» Y.left Y.hom :=
      ⟨HodgeAtoms.TwistInvariance.projectiveSpace_fin_isIntegral ℂ m,
        ⟨⟨⟨m, 𝟙 _, by simp [Y]⟩⟩⟩⟩
    have hInv : TauCeti.SheafOfModules.IsInvertible (R := Y.left.ringCatSheaf) O1_alg :=
      TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible_pullback projMap O1_proj
    have ha : ∀ z : P, a z = Point.underlying (Point.map (𝟙 Y) z) := fun z => by
      rw [Point.map_id]; rfl
    have hφ : ∀ (V : Y.left.Opens) (sec : Γ(Y.left, V)) (z : P) (hz : a z ∈ V),
        TauCeti.holomorphicStructureSheaf.toFun 𝓘(ℂ, Fin m → ℂ) _ (op ((Opens.map a).obj V))
          (φ.hom.app (op V) sec) ⟨z, hz⟩ = Point.evaluate V sec (Point.map (𝟙 Y) z) := by
      intro V sec z hz
      rw [Point.map_id]
      change TauCeti.holomorphicStructureSheaf.toFun 𝓘(ℂ, Fin m → ℂ) _ (op ((Opens.map a).obj V))
        ((pointwiseEvaluationRingSheafMorphism Y m a rfl).hom.app (op V) sec) ⟨z, hz⟩ = _
      rw [pointwiseEvaluationRingSheafMorphism_eq_map Y m]
      exact pointwiseEvaluationSheafMorphism_apply Y m V sec z hz
    have hW : IsOpenCover U := by
      have hProjCover : TopologicalSpace.IsOpenCover U_proj :=
        ProjectiveSpace.iSup_U m (ULift ℤ)
      apply IsOpenCover.mk
      apply SetLike.ext
      intro z
      refine ⟨fun _ => trivial, fun _ => Opens.mem_iSup.mpr ?_⟩
      exact hProjCover.exists_mem (projMap (a z))
    let N : TauCeti.AlgebraicGeometry.InvertibleSheaf Y.left := ⟨O1_alg, hInv⟩
    let hPull := invertiblePullbackHolomorphicLineBundle Y m hproj N a ha φ hφ
    letI : ContMDiffVectorBundle ω ℂ (generalAnalyticLineBundle Y N).Fiber
        𝓘(ℂ, Fin m → ℂ) := Classical.choose (Classical.choose_spec hPull.2)
    let L_m : P → Type := (generalAnalyticLineBundle Y N).Fiber
    let provider_class_L_m : CategoryTheory.Sheaf.H.{0, 0, 0, 0} Ostar 1 :=
      lineBundleClass m P L_m
    let class_L_m : CategoryTheory.Sheaf.H.{0, 0, 0, 0} Ostar 1 := provider_class_L_m
    (∃ (s : ∀ i : Fin (m + 1), LocalFrame m P L_m (U i))
      (ratio : ∀ i k : Fin (m + 1), (O.obj.obj (op (U i ⊓ U k)))ˣ),
      (∀ (i k : Fin (m + 1)) (z : (U i ⊓ U k : TopologicalSpace.Opens P)),
         TauCeti.holomorphicStructureSheaf.toFun 𝓘(ℂ, Fin m → ℂ) _ (op ((U i ⊓ U k : TopologicalSpace.Opens P)))
          (ratio i k).val z = Point.evaluate (U_alg i)
            (projMap.app (U_proj i)
              (Proj.awayToSection 𝒜 (MvPolynomial.X i)
                (ComplexProjectiveSpace.chartCoordinate i k))) z.1) ∧
      (∀ (i k : Fin (m + 1)) (z : (U i ⊓ U k : TopologicalSpace.Opens P)),
        (s k).toSection ⟨z.1, z.2.2⟩ =
          (TauCeti.holomorphicStructureSheaf.toFun 𝓘(ℂ, Fin m → ℂ) _ (op ((U i ⊓ U k : TopologicalSpace.Opens P)))
            (ratio i k).val z) • (s i).toSection ⟨z.1, z.2.1⟩) ∧
      (let C := (CategoryTheory.cechComplexFunctor
          (C := TopologicalSpace.Opens X) (A := AddCommGrpCat.{0}) U).obj
        ((CategoryTheory.sheafToPresheaf (Opens.grothendieckTopology X)
          AddCommGrpCat.{0}).obj Ostar)
        ∃ z : C.cycles 1,
          (∀ p : Fin 2 → Fin (m + 1),
            AddCommGrpCat.Hom.hom (C.iCycles 1 ≫ Limits.Pi.π _ p) z =
            Ostar.obj.map (homOfLE (le_inf
              (CategoryTheory.leOfHom (Limits.Pi.π (U ∘ p) (0 : Fin 2)))
              (CategoryTheory.leOfHom (Limits.Pi.π (U ∘ p) (1 : Fin 2))))).op
              (Additive.ofMul (ratio (p (0 : Fin 2)) (p (1 : Fin 2))))) ∧
          cechToSheafCohomologyComparison X (Fin (m + 1)) U hW Ostar 1
            ((C.homologyπ 1).hom z) = class_L_m)) := by
  intro 𝒜 Y P X a O Ostar φ projMap U_proj U_alg U O1_proj O1_alg
    hproj hInv ha hφ hW N hPull L_m provider_class_L_m class_L_m
  obtain ⟨_, _, _, _, _, ⟨s, r, _, ev, tr, h⟩⟩ := standard_cocycle m
  refine ⟨s, r, ev, fun i k z => (tr i k z).1, ?_⟩
  obtain ⟨z, _, hz, _, hclass, _⟩ := h _ U hW id (fun _ => le_rfl)
  exact ⟨z, hz, hclass⟩

end HodgeAtoms

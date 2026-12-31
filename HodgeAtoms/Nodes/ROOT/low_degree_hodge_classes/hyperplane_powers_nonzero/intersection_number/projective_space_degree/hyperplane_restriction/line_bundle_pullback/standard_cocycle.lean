module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.hyperplane_powers_nonzero.intersection_number.projective_space_degree.hyperplane_restriction.projective_space_smooth_relative_dimension
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.functorial_line_bundle_analytification.invertible_pullback_holomorphic_line_bundle
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.LocalTriviality
public import HodgeAtoms.Nodes.«def».cech_to_sheaf_cohomology_comparison
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.Projective
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.Manifold
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.ProjectiveHausdorff
import Other.AlgebraicGeometry.ComplexPoint.ProjectiveSecondCountable
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.functorial_line_bundle_analytification.pointwise_evaluation_sheaf_morphism
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.exponential_chern_class.line_bundle_class
public import HodgeAtoms.Nodes.«def».projective_variety
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.hyperplane_powers_nonzero.intersection_number.projective_space_degree.hyperplane_restriction.line_bundle_pullback.standard_cocycle.projective_space_is_projective_variety
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.hyperplane_powers_nonzero.intersection_number.projective_space_degree.hyperplane_restriction.line_bundle_pullback.standard_cocycle.evaluated_section_standard_frame
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.hyperplane_powers_nonzero.intersection_number.projective_space_degree.hyperplane_restriction.line_bundle_pullback.standard_cocycle.evaluated_section_overlap
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.hyperplane_powers_nonzero.intersection_number.projective_space_degree.hyperplane_restriction.line_bundle_pullback.standard_cocycle.frame_cocycle_class
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.exponential_chern_class.local_frame.bridge
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Polynomial.CoordinateSection
import TauCeti.AlgebraicGeometry.LineBundle.Pullback
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.exponential_chern_class.frame_extension_class_well_defined.frame_extension_exists.local_normal_form.child1
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.transition_class_tensor_laws

@[expose] public section

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite Bundle HomologicalComplex
open scoped Manifold ContDiff

namespace HodgeAtoms

/-- Auxiliary assembly for `standard_cocycle`: the evaluated standard frames and their
overlap ratios, which are the chart-coordinate units. -/
private theorem standardFrames_aux (m : ℕ)
    [GradedRing (ComplexProjectiveSpace.UniversalGrading m)]
    (Y : Over (Spec ↧ℂ))
    [SmoothOfRelativeDimension m Y.hom] [T2Space (ComplexPoint Y)]
    [SecondCountableTopology (ComplexPoint Y)]
    (X : TopCat.of (ComplexPoint Y) ⟶ Y.left.toTopCat)
    (ha : ∀ z : ComplexPoint Y, X z = Point.underlying (Point.map (𝟙 Y) z))
    [hSite : (Opens.map X).IsContinuous (Opens.grothendieckTopology Y.left)
      (Opens.grothendieckTopology (ComplexPoint Y))]
    (Ostar : Y.left.ringCatSheaf ⟶
      ((Opens.map X).sheafPushforwardContinuous RingCat
        (Opens.grothendieckTopology Y.left)
        (Opens.grothendieckTopology (ComplexPoint Y))).obj
        ((sheafCompose _ (forget₂ CommRingCat RingCat)).obj
          (TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin m → ℂ) (ComplexPoint Y))))
    (hφ : ∀ (V : Y.left.Opens) (sec : Γ(Y.left, V)) (z : ComplexPoint Y) (hz : X z ∈ V),
      TauCeti.holomorphicStructureSheaf.toFun 𝓘(ℂ, Fin m → ℂ) _ (op ((Opens.map X).obj V))
        (Ostar.hom.app (op V) sec) ⟨z, hz⟩ = Point.evaluate V sec (Point.map (𝟙 Y) z))
    [(PresheafOfModules.pushforward Ostar.hom).IsRightAdjoint]
    [(SheafOfModules.pushforward Ostar).IsRightAdjoint]
    (φ_comm : Y.left ⟶ Proj (ComplexProjectiveSpace.UniversalGrading m))
    (hInv : TauCeti.SheafOfModules.IsInvertible
      ((Scheme.Modules.pullback φ_comm).obj
        (Proj.twistingSheaf (ComplexProjectiveSpace.UniversalGrading m) 1)))
    [ContMDiffVectorBundle ω ℂ
      (generalAnalyticLineBundle Y
        ⟨(Scheme.Modules.pullback φ_comm).obj
          (Proj.twistingSheaf (ComplexProjectiveSpace.UniversalGrading m) 1), hInv⟩).Fiber
      𝓘(ℂ, Fin m → ℂ)]
    (eIso : (SheafOfModules.pullback Ostar).obj
        ((Scheme.Modules.pullback φ_comm).obj
          (Proj.twistingSheaf (ComplexProjectiveSpace.UniversalGrading m) 1)) ≅
      holomorphicSectionSheaf m (ComplexPoint Y) ℂ _
        (generalAnalyticLineBundle Y
          ⟨(Scheme.Modules.pullback φ_comm).obj
            (Proj.twistingSheaf (ComplexProjectiveSpace.UniversalGrading m) 1), hInv⟩))
    (he : readsEvaluatedSectionCoefficient Y Y (𝟙 Y) m
      ((Scheme.Modules.pullback φ_comm).obj
        (Proj.twistingSheaf (ComplexProjectiveSpace.UniversalGrading m) 1)) X Ostar
      (TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible
        ((Scheme.Modules.pullback φ_comm).obj
          (Proj.twistingSheaf (ComplexProjectiveSpace.UniversalGrading m) 1)))
      (generalAnalyticLineBundle Y
        ⟨(Scheme.Modules.pullback φ_comm).obj
          (Proj.twistingSheaf (ComplexProjectiveSpace.UniversalGrading m) 1), hInv⟩) eIso) :
    let 𝒜 : ℕ → Submodule (ULift ℤ) (MvPolynomial (Fin (m + 1)) (ULift ℤ)) :=
      ComplexProjectiveSpace.UniversalGrading m
    let U_proj (i : Fin (m + 1)) : (Proj 𝒜).Opens :=
      Proj.basicOpen 𝒜 (MvPolynomial.X i)
    let Uan (i : Fin (m + 1)) : TopologicalSpace.Opens (ComplexPoint Y) :=
      (Opens.map X).obj (φ_comm ⁻¹ᵁ U_proj i)
    let O1_alg : Y.left.Modules :=
      (Scheme.Modules.pullback φ_comm).obj (Proj.twistingSheaf 𝒜 1)
    let x_alg (i : Fin (m + 1)) : Γ(O1_alg, φ_comm ⁻¹ᵁ U_proj i) :=
      (((Scheme.Modules.pullbackPushforwardAdjunction φ_comm).unit.app
        (Proj.twistingSheaf 𝒜 1)).val.app (op (U_proj i)))
        (Proj.twistingSheaf.chartGenerator 1 (MvPolynomial.X i)
          ((MvPolynomial.mem_homogeneousSubmodule 1 _).2
            (MvPolynomial.isHomogeneous_X (R := ULift ℤ) i)) (U_proj i) le_rfl)
    ∃ (s : ∀ i : Fin (m + 1), LocalFrame m (ComplexPoint Y)
          (generalAnalyticLineBundle Y ⟨O1_alg, hInv⟩).Fiber (Uan i))
      (ratio : ∀ i k : Fin (m + 1),
        ((TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin m → ℂ) (ComplexPoint Y)).obj.obj
          (op (Uan i ⊓ Uan k)))ˣ),
      (∀ (i : Fin (m + 1)) (z : Uan i),
        (s i).toSection z =
          TauCeti.holomorphicSectionSheaf.toFun 𝓘(ℂ, Fin m → ℂ) ℂ
            (generalAnalyticLineBundle Y ⟨O1_alg, hInv⟩).Fiber
            (((SheafOfModules.pullbackPushforwardAdjunction Ostar).unit.app O1_alg ≫
              (SheafOfModules.pushforward Ostar).map eIso.hom).val.app
              (op (φ_comm ⁻¹ᵁ U_proj i)) (x_alg i)) z) ∧
      (∀ (i k : Fin (m + 1)) (z : ↥(Uan i ⊓ Uan k)),
        TauCeti.holomorphicStructureSheaf.toFun 𝓘(ℂ, Fin m → ℂ) _
            (op (Uan i ⊓ Uan k)) (ratio i k).val z =
          Point.evaluate (φ_comm ⁻¹ᵁ U_proj i)
            (φ_comm.app (U_proj i) (Proj.awayToSection 𝒜 (MvPolynomial.X i)
              (ComplexProjectiveSpace.chartCoordinate i k))) z.1) ∧
      (∀ (i k : Fin (m + 1)) (z : ↥(Uan i ⊓ Uan k)),
        (s k).toSection ⟨z.1, z.2.2⟩ =
            (TauCeti.holomorphicStructureSheaf.toFun 𝓘(ℂ, Fin m → ℂ) _
              (op (Uan i ⊓ Uan k)) (ratio i k).val z) • (s i).toSection ⟨z.1, z.2.1⟩ ∧
          (s i).toSection ⟨z.1, z.2.1⟩ =
            (TauCeti.holomorphicStructureSheaf.toFun 𝓘(ℂ, Fin m → ℂ) _
              (op (Uan i ⊓ Uan k)) ((ratio i k)⁻¹).val z) • (s k).toSection ⟨z.1, z.2.2⟩) ∧
      (∀ (i k : Fin (m + 1)) (x : ↥(Uan i ⊓ Uan k)),
        (s k).toSection ⟨x.1, x.2.2⟩ =
          ((ratio i k).val x) • (s i).toSection ⟨x.1, x.2.1⟩) := by
  intro 𝒜 U_proj Uan O1_alg x_alg
  let φ : Fin (m + 1) → (Proj 𝒜).Opens := U_proj
  obtain ⟨s, hs⟩ := evaluatedSection_standardFrame m Y X ha Ostar hφ φ_comm hInv eIso he
  let Uan : Fin (m + 1) → TopologicalSpace.Opens (ComplexPoint Y) :=
    fun i => (Opens.map X).obj (φ_comm ⁻¹ᵁ φ i)
  -- Restricted frames on the overlaps `Uan i ⊓ Uan k`.
  let frameW : ∀ i k : Fin (m + 1),
      LocalFrame m (ComplexPoint Y) (generalAnalyticLineBundle Y ⟨O1_alg, hInv⟩).Fiber
        (Uan i ⊓ Uan k) :=
    fun i k => LocalFrame.mk (fun x => (s k).toSection (Opens.inclusion inf_le_right x)) (by
      let _ : ∀ x, AddCommGroup ((generalAnalyticLineBundle Y ⟨O1_alg, hInv⟩).Fiber x) :=
        fun _ => Module.addCommMonoidToAddCommGroup ℂ
      exact ((s k).isLocalFrameOn.mono inf_le_right).congr fun _ x hx => by
        have hxW : x ∈ Uan i ⊓ Uan k := hx
        have hxU : x ∈ Uan k := hxW.2
        classical
        show (if hx : x ∈ Uan k then (s k).toSection ⟨x, hx⟩ else 0) =
            (if hx : x ∈ Uan i ⊓ Uan k then
              (s k).toSection (Opens.inclusion inf_le_right ⟨x, hx⟩) else 0)
        simp only [hxU, hxW, ↓reduceDIte]
        rfl)
  -- Ratio units from `localFrame_ratio_exists`.
  let ratio : ∀ i k : Fin (m + 1),
      ((TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin m → ℂ) (ComplexPoint Y)).obj.obj
        (op (Uan i ⊓ Uan k)))ˣ :=
    fun i k => Additive.toMul (Classical.choose (localFrame_ratio_exists m (ComplexPoint Y)
      (generalAnalyticLineBundle Y ⟨O1_alg, hInv⟩).Fiber (Uan i) (s i)
      (Uan i ⊓ Uan k) inf_le_left (frameW i k)))
  have hratio_spec : ∀ i k (x : ↥(Uan i ⊓ Uan k)),
      (s k).toSection ⟨x.1, x.2.2⟩ =
        ((ratio i k).val x) • (s i).toSection ⟨x.1, x.2.1⟩ :=
    fun i k x => (Classical.choose_spec (localFrame_ratio_exists m (ComplexPoint Y)
      (generalAnalyticLineBundle Y ⟨O1_alg, hInv⟩).Fiber (Uan i) (s i)
      (Uan i ⊓ Uan k) inf_le_left (frameW i k))).1 x
  have hC1 : ∀ i k (z : ↥(Uan i ⊓ Uan k)),
      (s k).toSection ⟨z.1, z.2.2⟩ =
        (TauCeti.holomorphicStructureSheaf.toFun 𝓘(ℂ, Fin m → ℂ) _
          (op (Uan i ⊓ Uan k)) (ratio i k).val z) • (s i).toSection ⟨z.1, z.2.1⟩ := by
    intro i k z
    exact hratio_spec i k z
  -- The ratio unit evaluates to the chart-coordinate function, by cancellation.
  have hB' : ∀ i k (z : ↥(Uan i ⊓ Uan k)),
      ((ratio i k).val z) =
        Point.evaluate (φ_comm ⁻¹ᵁ φ i)
          (φ_comm.app (φ i) (Proj.awayToSection 𝒜 (MvPolynomial.X i)
            (ComplexProjectiveSpace.chartCoordinate i k))) z.1 := by
    intro i k z
    have hover := evaluatedSection_overlap m Y X ha Ostar hφ φ_comm
      (TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible O1_alg).I
      (generalAnalyticLineBundle Y ⟨O1_alg, hInv⟩) eIso i k z
    have hval : (s k).toSection ⟨z.1, z.2.2⟩ =
        Point.evaluate (φ_comm ⁻¹ᵁ φ i)
            (φ_comm.app (φ i) (Proj.awayToSection 𝒜 (MvPolynomial.X i)
              (ComplexProjectiveSpace.chartCoordinate i k))) z.1 •
          (s i).toSection ⟨z.1, z.2.1⟩ := by
      rw [hs k ⟨z.1, z.2.2⟩, hs i ⟨z.1, z.2.1⟩]
      exact hover
    exact (smul_left_injective (R := ℂ) ((s i).ne_zero ⟨z.1, z.2.1⟩))
      ((hratio_spec i k z).symm.trans hval)
  have hB : ∀ i k (z : ↥(Uan i ⊓ Uan k)),
      TauCeti.holomorphicStructureSheaf.toFun 𝓘(ℂ, Fin m → ℂ) _
          (op (Uan i ⊓ Uan k)) (ratio i k).val z =
        Point.evaluate (φ_comm ⁻¹ᵁ φ i)
          (φ_comm.app (φ i) (Proj.awayToSection 𝒜 (MvPolynomial.X i)
            (ComplexProjectiveSpace.chartCoordinate i k))) z.1 := by
    intro i k z
    exact hB' i k z
  have hC2' : ∀ i k (z : ↥(Uan i ⊓ Uan k)),
      (s i).toSection ⟨z.1, z.2.1⟩ =
        (((ratio i k)⁻¹).val z) • (s k).toSection ⟨z.1, z.2.2⟩ := by
    intro i k z
    have hmul : ((ratio i k)⁻¹).val * (ratio i k).val =
        (1 : (TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin m → ℂ)
          (ComplexPoint Y)).obj.obj (op (Uan i ⊓ Uan k))) :=
      Units.inv_mul _
    have hmul' : (((ratio i k)⁻¹).val : (TauCeti.holomorphicStructureSheaf
            𝓘(ℂ, Fin m → ℂ) (ComplexPoint Y)).obj.obj (op (Uan i ⊓ Uan k))) z *
          (((ratio i k).val : (TauCeti.holomorphicStructureSheaf
            𝓘(ℂ, Fin m → ℂ) (ComplexPoint Y)).obj.obj (op (Uan i ⊓ Uan k))) z) = 1 := by
      have hx := congrArg (fun f : (TauCeti.holomorphicStructureSheaf
          𝓘(ℂ, Fin m → ℂ) (ComplexPoint Y)).obj.obj (op (Uan i ⊓ Uan k)) => (f : _) z) hmul
      rw [TauCeti.holomorphicStructureSheaf.mul_apply,
        TauCeti.holomorphicStructureSheaf.one_apply] at hx
      exact hx
    have hr_ne : (((ratio i k).val : (TauCeti.holomorphicStructureSheaf
          𝓘(ℂ, Fin m → ℂ) (ComplexPoint Y)).obj.obj (op (Uan i ⊓ Uan k))) z) ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at hmul'
      exact one_ne_zero hmul'.symm
    have hrinv : (((ratio i k)⁻¹).val : (TauCeti.holomorphicStructureSheaf
          𝓘(ℂ, Fin m → ℂ) (ComplexPoint Y)).obj.obj (op (Uan i ⊓ Uan k))) z =
        ((((ratio i k).val : (TauCeti.holomorphicStructureSheaf
          𝓘(ℂ, Fin m → ℂ) (ComplexPoint Y)).obj.obj (op (Uan i ⊓ Uan k))) z))⁻¹ :=
      eq_inv_of_mul_eq_one_left hmul'
    rw [hrinv, hratio_spec i k z, smul_smul, inv_mul_cancel₀ hr_ne, one_smul]
  have hC2 : ∀ i k (z : ↥(Uan i ⊓ Uan k)),
      (s i).toSection ⟨z.1, z.2.1⟩ =
        (TauCeti.holomorphicStructureSheaf.toFun 𝓘(ℂ, Fin m → ℂ) _
          (op (Uan i ⊓ Uan k)) ((ratio i k)⁻¹).val z) • (s k).toSection ⟨z.1, z.2.2⟩ := by
    intro i k z
    exact hC2' i k z
  refine ⟨s, ratio, hs, hB, fun i k z => ⟨hC1 i k z, hC2 i k z⟩, hratio_spec⟩


/-- Auxiliary refinement step for `standard_cocycle`: restricted frames and ratio
units on a refinement give the Cech cocycle representing the line bundle class. -/
private theorem standardFrames_refinement_aux (m : ℕ)
    [GradedRing (ComplexProjectiveSpace.UniversalGrading m)]
    (Y : Over (Spec ↧ℂ))
    [SmoothOfRelativeDimension m Y.hom] [T2Space (ComplexPoint Y)]
    [SecondCountableTopology (ComplexPoint Y)]
    (X : TopCat.of (ComplexPoint Y) ⟶ Y.left.toTopCat)
    (φ_comm : Y.left ⟶ Proj (ComplexProjectiveSpace.UniversalGrading m))
    (hInv : TauCeti.SheafOfModules.IsInvertible
      ((Scheme.Modules.pullback φ_comm).obj
        (Proj.twistingSheaf (ComplexProjectiveSpace.UniversalGrading m) 1)))
    [ContMDiffVectorBundle ω ℂ
      (generalAnalyticLineBundle Y
        ⟨(Scheme.Modules.pullback φ_comm).obj
          (Proj.twistingSheaf (ComplexProjectiveSpace.UniversalGrading m) 1), hInv⟩).Fiber
      𝓘(ℂ, Fin m → ℂ)]
    (s : ∀ i : Fin (m + 1), LocalFrame m (ComplexPoint Y)
      (generalAnalyticLineBundle Y
        ⟨(Scheme.Modules.pullback φ_comm).obj
          (Proj.twistingSheaf (ComplexProjectiveSpace.UniversalGrading m) 1), hInv⟩).Fiber
      ((Opens.map X).obj (φ_comm ⁻¹ᵁ
        Proj.basicOpen (ComplexProjectiveSpace.UniversalGrading m) (MvPolynomial.X i))))
    (ratio : ∀ i k : Fin (m + 1),
      ((TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin m → ℂ) (ComplexPoint Y)).obj.obj
        (op ((Opens.map X).obj (φ_comm ⁻¹ᵁ
            Proj.basicOpen (ComplexProjectiveSpace.UniversalGrading m) (MvPolynomial.X i)) ⊓
          (Opens.map X).obj (φ_comm ⁻¹ᵁ
            Proj.basicOpen (ComplexProjectiveSpace.UniversalGrading m) (MvPolynomial.X k)))))ˣ)
    (hratio_spec : ∀ i k : Fin (m + 1),
      ∀ x : ↥((Opens.map X).obj (φ_comm ⁻¹ᵁ
            Proj.basicOpen (ComplexProjectiveSpace.UniversalGrading m) (MvPolynomial.X i)) ⊓
          (Opens.map X).obj (φ_comm ⁻¹ᵁ
            Proj.basicOpen (ComplexProjectiveSpace.UniversalGrading m) (MvPolynomial.X k))),
      (s k).toSection ⟨x.1, x.2.2⟩ =
        ((ratio i k).val x) • (s i).toSection ⟨x.1, x.2.1⟩) :
    let 𝒜 : ℕ → Submodule (ULift ℤ) (MvPolynomial (Fin (m + 1)) (ULift ℤ)) :=
      ComplexProjectiveSpace.UniversalGrading m
    let U_proj (i : Fin (m + 1)) : (Proj 𝒜).Opens :=
      Proj.basicOpen 𝒜 (MvPolynomial.X i)
    let Uan (i : Fin (m + 1)) : TopologicalSpace.Opens (ComplexPoint Y) :=
      (Opens.map X).obj (φ_comm ⁻¹ᵁ U_proj i)
    let O1_alg : Y.left.Modules :=
      (Scheme.Modules.pullback φ_comm).obj (Proj.twistingSheaf 𝒜 1)
    (∀ (A : Type) (W : A → TopologicalSpace.Opens (TopCat.of (ComplexPoint Y)))
        (hW : TopologicalSpace.IsOpenCover W)
        (τ : A → Fin (m + 1)) (hτ : ∀ a_idx : A, W a_idx ≤ Uan (τ a_idx)),
        let C_W := (CategoryTheory.cechComplexFunctor
            (C := TopologicalSpace.Opens (TopCat.of (ComplexPoint Y)))
            (A := AddCommGrpCat.{0}) W).obj
          ((CategoryTheory.sheafToPresheaf
            (Opens.grothendieckTopology (TopCat.of (ComplexPoint Y))) AddCommGrpCat.{0}).obj
            ((CategoryTheory.Sheaf.additiveUnitsFunctor _).obj
              (TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin m → ℂ) (ComplexPoint Y))))
        ∃ (z z_inv : C_W.cycles 1),
          (∀ p : Fin 2 → A,
            AddCommGrpCat.Hom.hom (C_W.iCycles 1 ≫ Limits.Pi.π _ p) z =
            ((CategoryTheory.Sheaf.additiveUnitsFunctor _).obj
              (TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin m → ℂ) (ComplexPoint Y))).obj.map
              (homOfLE (le_inf
                ((CategoryTheory.leOfHom (Limits.Pi.π (W ∘ p) (0 : Fin 2))).trans
                  (hτ (p (0 : Fin 2))))
                ((CategoryTheory.leOfHom (Limits.Pi.π (W ∘ p) (1 : Fin 2))).trans
                  (hτ (p (1 : Fin 2)))))).op
              (Additive.ofMul (ratio (τ (p (0 : Fin 2))) (τ (p (1 : Fin 2)))))) ∧
          (∀ p : Fin 2 → A,
            AddCommGrpCat.Hom.hom (C_W.iCycles 1 ≫ Limits.Pi.π _ p) z_inv =
            ((CategoryTheory.Sheaf.additiveUnitsFunctor _).obj
              (TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin m → ℂ) (ComplexPoint Y))).obj.map
              (homOfLE (le_inf
                ((CategoryTheory.leOfHom (Limits.Pi.π (W ∘ p) (0 : Fin 2))).trans
                  (hτ (p (0 : Fin 2))))
                ((CategoryTheory.leOfHom (Limits.Pi.π (W ∘ p) (1 : Fin 2))).trans
                  (hτ (p (1 : Fin 2)))))).op
              (Additive.ofMul (α := ((TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin m → ℂ) (ComplexPoint Y)).obj.obj (op (Uan (τ (p (0 : Fin 2))) ⊓ Uan (τ (p (1 : Fin 2))))))ˣ) ((ratio (τ (p (0 : Fin 2))) (τ (p (1 : Fin 2))))⁻¹))) ∧
          cechToSheafCohomologyComparison (TopCat.of (ComplexPoint Y)) A W hW
              ((CategoryTheory.Sheaf.additiveUnitsFunctor _).obj
                (TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin m → ℂ) (ComplexPoint Y))) 1
              ((C_W.homologyπ 1).hom z) =
            lineBundleClass m (ComplexPoint Y)
              (generalAnalyticLineBundle Y ⟨O1_alg, hInv⟩).Fiber ∧
          cechToSheafCohomologyComparison (TopCat.of (ComplexPoint Y)) A W hW
              ((CategoryTheory.Sheaf.additiveUnitsFunctor _).obj
                (TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin m → ℂ) (ComplexPoint Y))) 1
              ((C_W.homologyπ 1).hom z_inv) =
            -lineBundleClass m (ComplexPoint Y)
              (generalAnalyticLineBundle Y ⟨O1_alg, hInv⟩).Fiber) := by
  intro 𝒜 U_proj Uan O1_alg
  -- Refinement (ii): restrict frames and ratio units, apply frameCocycle_cech_class.
  intro A W hW τ hτ C_W
  let e_frame : ∀ a_idx : A,
      LocalFrame m (ComplexPoint Y) (generalAnalyticLineBundle Y ⟨O1_alg, hInv⟩).Fiber
        (W a_idx) :=
    fun a_idx => LocalFrame.mk
      (fun x => (s (τ a_idx)).toSection (Opens.inclusion (hτ a_idx) x)) (by
      let _ : ∀ x, AddCommGroup ((generalAnalyticLineBundle Y ⟨O1_alg, hInv⟩).Fiber x) :=
        fun _ => Module.addCommMonoidToAddCommGroup ℂ
      exact ((s (τ a_idx)).isLocalFrameOn.mono (hτ a_idx)).congr fun _ x hx => by
        have hxW : x ∈ W a_idx := hx
        have hxU : x ∈ Uan (τ a_idx) := hτ a_idx hxW
        classical
        show (if hx : x ∈ Uan (τ a_idx) then (s (τ a_idx)).toSection ⟨x, hx⟩ else 0) =
            (if hx : x ∈ W a_idx then
              (s (τ a_idx)).toSection (Opens.inclusion (hτ a_idx) ⟨x, hx⟩) else 0)
        simp only [hxU, hxW, ↓reduceDIte]
        rfl)
  let c : ∀ a_idx b_idx : A,
      ((TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin m → ℂ) (ComplexPoint Y)).obj.obj
        (op (W a_idx ⊓ W b_idx)))ˣ :=
    fun a_idx b_idx => Additive.toMul
      (((CategoryTheory.Sheaf.additiveUnitsFunctor _).obj
        (TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin m → ℂ) (ComplexPoint Y))).obj.map
        (homOfLE (le_inf (inf_le_left.trans (hτ a_idx)) (inf_le_right.trans (hτ b_idx)))).op
        (Additive.ofMul (ratio (τ a_idx) (τ b_idx))))
  have hc : ∀ (a_idx b_idx : A) (x : ↥(W a_idx ⊓ W b_idx)),
      (e_frame b_idx).toSection ⟨x.1, x.2.2⟩ =
        (TauCeti.holomorphicStructureSheaf.toFun 𝓘(ℂ, Fin m → ℂ) _
          (op (W a_idx ⊓ W b_idx)) (c a_idx b_idx).val x) •
          (e_frame a_idx).toSection ⟨x.1, x.2.1⟩ := by
    intro a_idx b_idx x
    show (s (τ b_idx)).toSection ⟨x.1, hτ b_idx x.2.2⟩ =
        (TauCeti.holomorphicStructureSheaf.toFun 𝓘(ℂ, Fin m → ℂ) _
          (op (W a_idx ⊓ W b_idx)) (c a_idx b_idx).val x) •
          (s (τ a_idx)).toSection ⟨x.1, hτ a_idx x.2.1⟩
    have hcoe : ((c a_idx b_idx).val x) =
        ((ratio (τ a_idx) (τ b_idx)).val ⟨x.1, ⟨hτ a_idx x.2.1, hτ b_idx x.2.2⟩⟩) :=
      holomorphicUnits_map_apply m (ComplexPoint Y) (le_inf (inf_le_left.trans (hτ a_idx)) (inf_le_right.trans (hτ b_idx)))
        (ratio (τ a_idx) (τ b_idx)) x
    have h1 := hratio_spec (τ a_idx) (τ b_idx) ⟨x.1, ⟨hτ a_idx x.2.1, hτ b_idx x.2.2⟩⟩
    change (s (τ b_idx)).toSection ⟨x.1, hτ b_idx x.2.2⟩ =
        ((c a_idx b_idx).val x) • (s (τ a_idx)).toSection ⟨x.1, hτ a_idx x.2.1⟩
    rw [hcoe]
    exact h1
  obtain ⟨z, z_inv, hz, hz_inv, hcomp, hcomp_inv⟩ :=
    frameCocycle_cech_class m (ComplexPoint Y) _ A W hW e_frame c hc
  refine ⟨z, z_inv, fun p => ?_, fun p => ?_, hcomp, hcomp_inv⟩
  · refine (hz p).trans ?_
    have hceq : Additive.ofMul (c (p 0) (p 1)) =
        (((CategoryTheory.Sheaf.additiveUnitsFunctor _).obj
          (TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin m → ℂ) (ComplexPoint Y))).obj.map
          (homOfLE (le_inf (inf_le_left.trans (hτ (p 0))) (inf_le_right.trans (hτ (p 1))))).op
          (Additive.ofMul (ratio (τ (p 0)) (τ (p 1))))) := rfl
    have step1 : (((CategoryTheory.Sheaf.additiveUnitsFunctor _).obj
          (TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin m → ℂ) (ComplexPoint Y))).obj.map
          (homOfLE (le_inf (CategoryTheory.leOfHom (Limits.Pi.π (W ∘ p) (0 : Fin 2)))
            (CategoryTheory.leOfHom (Limits.Pi.π (W ∘ p) (1 : Fin 2))))).op)
        (Additive.ofMul (c (p 0) (p 1))) =
      (((CategoryTheory.Sheaf.additiveUnitsFunctor _).obj
          (TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin m → ℂ) (ComplexPoint Y))).obj.map
          (homOfLE (le_inf
            ((CategoryTheory.leOfHom (Limits.Pi.π (W ∘ p) (0 : Fin 2))).trans (hτ (p 0)))
            ((CategoryTheory.leOfHom (Limits.Pi.π (W ∘ p) (1 : Fin 2))).trans (hτ (p 1))))).op)
        (Additive.ofMul (ratio (τ (p 0)) (τ (p 1)))) := by
      refine (congrArg (fun w => ConcreteCategory.hom
        ((((CategoryTheory.Sheaf.additiveUnitsFunctor _).obj
          (TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin m → ℂ) (ComplexPoint Y))).obj.map
          (homOfLE (le_inf (CategoryTheory.leOfHom (Limits.Pi.π (W ∘ p) (0 : Fin 2)))
            (CategoryTheory.leOfHom (Limits.Pi.π (W ∘ p) (1 : Fin 2))))).op)) w) hceq).trans ?_
      have ecat : ((((CategoryTheory.Sheaf.additiveUnitsFunctor _).obj
            (TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin m → ℂ) (ComplexPoint Y))).obj.map
            (homOfLE (le_inf (inf_le_left.trans (hτ (p 0)))
              (inf_le_right.trans (hτ (p 1))))).op) ≫
          (((CategoryTheory.Sheaf.additiveUnitsFunctor _).obj
            (TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin m → ℂ) (ComplexPoint Y))).obj.map
            (homOfLE (le_inf (CategoryTheory.leOfHom (Limits.Pi.π (W ∘ p) (0 : Fin 2)))
              (CategoryTheory.leOfHom (Limits.Pi.π (W ∘ p) (1 : Fin 2))))).op)) =
        (((CategoryTheory.Sheaf.additiveUnitsFunctor _).obj
            (TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin m → ℂ) (ComplexPoint Y))).obj.map
            (homOfLE (le_inf
              ((CategoryTheory.leOfHom (Limits.Pi.π (W ∘ p) (0 : Fin 2))).trans (hτ (p 0)))
              ((CategoryTheory.leOfHom (Limits.Pi.π (W ∘ p) (1 : Fin 2))).trans
                (hτ (p 1))))).op) := by
        rw [← Functor.map_comp]
        congr 1
      exact (ConcreteCategory.comp_apply _ _ _).symm.trans
        (congrArg (fun g : ((((CategoryTheory.Sheaf.additiveUnitsFunctor _).obj
              (TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin m → ℂ) (ComplexPoint Y))).obj.obj
              (op (Uan (τ (p 0)) ⊓ Uan (τ (p 1))))) ⟶
            (((CategoryTheory.Sheaf.additiveUnitsFunctor _).obj
              (TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin m → ℂ) (ComplexPoint Y))).obj.obj
              (op (∏ᶜ fun a => W (p a))))) => ConcreteCategory.hom g
          (Additive.ofMul (ratio (τ (p 0)) (τ (p 1))))) ecat)
    exact step1
  · refine (hz_inv p).trans ?_
    have hceq : Additive.ofMul (α := ((TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin m → ℂ) (ComplexPoint Y)).obj.obj (op (W (p 0) ⊓ W (p 1))))ˣ) ((c (p 0) (p 1))⁻¹) =
        (((CategoryTheory.Sheaf.additiveUnitsFunctor _).obj
          (TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin m → ℂ) (ComplexPoint Y))).obj.map
          (homOfLE (le_inf (inf_le_left.trans (hτ (p 0))) (inf_le_right.trans (hτ (p 1))))).op
          (Additive.ofMul (α := ((TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin m → ℂ) (ComplexPoint Y)).obj.obj (op (Uan (τ (p 0)) ⊓ Uan (τ (p 1)))))ˣ) ((ratio (τ (p 0)) (τ (p 1)))⁻¹))) := by
      rw [ofMul_inv, ofMul_inv]
      have hrfl : Additive.ofMul (c (p 0) (p 1)) =
          (((CategoryTheory.Sheaf.additiveUnitsFunctor _).obj
            (TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin m → ℂ) (ComplexPoint Y))).obj.map
            (homOfLE (le_inf (inf_le_left.trans (hτ (p 0))) (inf_le_right.trans (hτ (p 1))))).op
            (Additive.ofMul (ratio (τ (p 0)) (τ (p 1))))) := rfl
      refine (congrArg Neg.neg hrfl).trans ?_
      exact (map_neg _ _).symm
    have step1 : (((CategoryTheory.Sheaf.additiveUnitsFunctor _).obj
          (TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin m → ℂ) (ComplexPoint Y))).obj.map
          (homOfLE (le_inf (CategoryTheory.leOfHom (Limits.Pi.π (W ∘ p) (0 : Fin 2)))
            (CategoryTheory.leOfHom (Limits.Pi.π (W ∘ p) (1 : Fin 2))))).op)
        (Additive.ofMul (α := ((TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin m → ℂ) (ComplexPoint Y)).obj.obj (op (W (p 0) ⊓ W (p 1))))ˣ) ((c (p 0) (p 1))⁻¹)) =
      (((CategoryTheory.Sheaf.additiveUnitsFunctor _).obj
          (TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin m → ℂ) (ComplexPoint Y))).obj.map
          (homOfLE (le_inf
            ((CategoryTheory.leOfHom (Limits.Pi.π (W ∘ p) (0 : Fin 2))).trans (hτ (p 0)))
            ((CategoryTheory.leOfHom (Limits.Pi.π (W ∘ p) (1 : Fin 2))).trans (hτ (p 1))))).op)
        (Additive.ofMul (α := ((TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin m → ℂ) (ComplexPoint Y)).obj.obj (op (Uan (τ (p 0)) ⊓ Uan (τ (p 1)))))ˣ) ((ratio (τ (p 0)) (τ (p 1)))⁻¹)) := by
      refine (congrArg (fun w => ConcreteCategory.hom
        ((((CategoryTheory.Sheaf.additiveUnitsFunctor _).obj
          (TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin m → ℂ) (ComplexPoint Y))).obj.map
          (homOfLE (le_inf (CategoryTheory.leOfHom (Limits.Pi.π (W ∘ p) (0 : Fin 2)))
            (CategoryTheory.leOfHom (Limits.Pi.π (W ∘ p) (1 : Fin 2))))).op)) w) hceq).trans ?_
      have ecat : ((((CategoryTheory.Sheaf.additiveUnitsFunctor _).obj
            (TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin m → ℂ) (ComplexPoint Y))).obj.map
            (homOfLE (le_inf (inf_le_left.trans (hτ (p 0)))
              (inf_le_right.trans (hτ (p 1))))).op) ≫
          (((CategoryTheory.Sheaf.additiveUnitsFunctor _).obj
            (TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin m → ℂ) (ComplexPoint Y))).obj.map
            (homOfLE (le_inf (CategoryTheory.leOfHom (Limits.Pi.π (W ∘ p) (0 : Fin 2)))
              (CategoryTheory.leOfHom (Limits.Pi.π (W ∘ p) (1 : Fin 2))))).op)) =
        (((CategoryTheory.Sheaf.additiveUnitsFunctor _).obj
            (TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin m → ℂ) (ComplexPoint Y))).obj.map
            (homOfLE (le_inf
              ((CategoryTheory.leOfHom (Limits.Pi.π (W ∘ p) (0 : Fin 2))).trans (hτ (p 0)))
              ((CategoryTheory.leOfHom (Limits.Pi.π (W ∘ p) (1 : Fin 2))).trans
                (hτ (p 1))))).op) := by
        rw [← Functor.map_comp]
        congr 1
      exact (ConcreteCategory.comp_apply _ _ _).symm.trans
        (congrArg (fun g : ((((CategoryTheory.Sheaf.additiveUnitsFunctor _).obj
              (TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin m → ℂ) (ComplexPoint Y))).obj.obj
              (op (Uan (τ (p 0)) ⊓ Uan (τ (p 1))))) ⟶
            (((CategoryTheory.Sheaf.additiveUnitsFunctor _).obj
              (TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin m → ℂ) (ComplexPoint Y))).obj.obj
              (op (∏ᶜ fun a => W (p a))))) => ConcreteCategory.hom g
          (Additive.ofMul (α := ((TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin m → ℂ) (ComplexPoint Y)).obj.obj (op (Uan (τ (p 0)) ⊓ Uan (τ (p 1)))))ˣ) ((ratio (τ (p 0)) (τ (p 1)))⁻¹))) ecat)
    exact step1

/-- Auxiliary general-frame step for `standard_cocycle`: arbitrary local frames and
their overlap units give Cech cycles representing the line bundle class and its negative. -/
private theorem generalFrames_aux (m : ℕ) [GradedRing (ComplexProjectiveSpace.UniversalGrading m)] (Y : Over (Spec ↧ℂ))
    [SmoothOfRelativeDimension m Y.hom] [T2Space (ComplexPoint Y)]
    [SecondCountableTopology (ComplexPoint Y)]
    (φ_comm : Y.left ⟶ Proj (ComplexProjectiveSpace.UniversalGrading m))
    (hInv : TauCeti.SheafOfModules.IsInvertible
      ((Scheme.Modules.pullback φ_comm).obj
        (Proj.twistingSheaf (ComplexProjectiveSpace.UniversalGrading m) 1)))
    [ContMDiffVectorBundle ω ℂ
      (generalAnalyticLineBundle Y
        ⟨(Scheme.Modules.pullback φ_comm).obj
          (Proj.twistingSheaf (ComplexProjectiveSpace.UniversalGrading m) 1), hInv⟩).Fiber
      𝓘(ℂ, Fin m → ℂ)] :
    let O1_alg : Y.left.Modules :=
      (Scheme.Modules.pullback φ_comm).obj
        (Proj.twistingSheaf (ComplexProjectiveSpace.UniversalGrading m) 1)
    ∀ (A : Type) (W : A → TopologicalSpace.Opens (TopCat.of (ComplexPoint Y)))
      (hW : TopologicalSpace.IsOpenCover W)
      (e_frame : ∀ a_idx : A, LocalFrame m (ComplexPoint Y)
        (generalAnalyticLineBundle Y ⟨O1_alg, hInv⟩).Fiber (W a_idx))
      (c : ∀ a_idx b_idx : A,
        ((TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin m → ℂ) (ComplexPoint Y)).obj.obj
          (op (W a_idx ⊓ W b_idx)))ˣ),
      (∀ (a_idx b_idx : A) (x : ↥(W a_idx ⊓ W b_idx)),
        (e_frame b_idx).toSection ⟨x.1, x.2.2⟩ =
          (TauCeti.holomorphicStructureSheaf.toFun 𝓘(ℂ, Fin m → ℂ) _
            (op (W a_idx ⊓ W b_idx)) (c a_idx b_idx).val x) •
            (e_frame a_idx).toSection ⟨x.1, x.2.1⟩) →
      let C_W := (CategoryTheory.cechComplexFunctor
          (C := TopologicalSpace.Opens (TopCat.of (ComplexPoint Y))) (A := AddCommGrpCat.{0}) W).obj
        ((CategoryTheory.sheafToPresheaf
          (Opens.grothendieckTopology (TopCat.of (ComplexPoint Y))) AddCommGrpCat.{0}).obj
          ((CategoryTheory.Sheaf.additiveUnitsFunctor _).obj
            (TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin m → ℂ) (ComplexPoint Y))))
      ∃ (z z_inv : C_W.cycles 1),
        (∀ p : Fin 2 → A,
          AddCommGrpCat.Hom.hom (C_W.iCycles 1 ≫ Limits.Pi.π _ p) z =
          ((CategoryTheory.Sheaf.additiveUnitsFunctor _).obj
            (TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin m → ℂ) (ComplexPoint Y))).obj.map
            (homOfLE (le_inf
              (CategoryTheory.leOfHom (Limits.Pi.π (W ∘ p) (0 : Fin 2)))
              (CategoryTheory.leOfHom (Limits.Pi.π (W ∘ p) (1 : Fin 2))))).op
            (Additive.ofMul (c (p (0 : Fin 2)) (p (1 : Fin 2))))) ∧
        (∀ p : Fin 2 → A,
          AddCommGrpCat.Hom.hom (C_W.iCycles 1 ≫ Limits.Pi.π _ p) z_inv =
          ((CategoryTheory.Sheaf.additiveUnitsFunctor _).obj
            (TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin m → ℂ) (ComplexPoint Y))).obj.map
            (homOfLE (le_inf
              (CategoryTheory.leOfHom (Limits.Pi.π (W ∘ p) (0 : Fin 2)))
              (CategoryTheory.leOfHom (Limits.Pi.π (W ∘ p) (1 : Fin 2))))).op
            (Additive.ofMul
              (α := ((TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin m → ℂ) (ComplexPoint Y)).obj.obj
                (op (W (p (0 : Fin 2)) ⊓ W (p (1 : Fin 2)))))ˣ)
              ((c (p (0 : Fin 2)) (p (1 : Fin 2)))⁻¹))) ∧
        cechToSheafCohomologyComparison (TopCat.of (ComplexPoint Y)) A W hW
            ((CategoryTheory.Sheaf.additiveUnitsFunctor _).obj
              (TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin m → ℂ) (ComplexPoint Y))) 1
            ((C_W.homologyπ 1).hom z) =
          lineBundleClass m (ComplexPoint Y) (generalAnalyticLineBundle Y ⟨O1_alg, hInv⟩).Fiber ∧
        cechToSheafCohomologyComparison (TopCat.of (ComplexPoint Y)) A W hW
            ((CategoryTheory.Sheaf.additiveUnitsFunctor _).obj
              (TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin m → ℂ) (ComplexPoint Y))) 1
            ((C_W.homologyπ 1).hom z_inv) =
          -lineBundleClass m (ComplexPoint Y) (generalAnalyticLineBundle Y ⟨O1_alg, hInv⟩).Fiber := by
  intro O1_alg A W hW e_frame c hc C_W
  exact frameCocycle_cech_class m (ComplexPoint Y) _ A W hW e_frame c hc


/-- Auxiliary general-frame body for `standard_cocycle`. -/
private theorem general_body_aux (m : ℕ)
    [GradedRing (ComplexProjectiveSpace.UniversalGrading m)]
    (Y : Over (Spec ↧ℂ))
    [SmoothOfRelativeDimension m Y.hom]
    (a : TopCat.of (ComplexPoint Y) ⟶ Y.left.toTopCat)
    (ha : ∀ z : ComplexPoint Y, a z = Point.underlying (Point.map (𝟙 Y) z))
    [hSite : (Opens.map a).IsContinuous (Opens.grothendieckTopology Y.left)
      (Opens.grothendieckTopology (ComplexPoint Y))]
    (φ : Y.left.ringCatSheaf ⟶
      ((Opens.map a).sheafPushforwardContinuous RingCat
        (Opens.grothendieckTopology Y.left)
        (Opens.grothendieckTopology (ComplexPoint Y))).obj
        ((sheafCompose _ (forget₂ CommRingCat RingCat)).obj
          (TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin m → ℂ) (ComplexPoint Y))))
    (hφ : ∀ (V : Y.left.Opens) (sec : Γ(Y.left, V)) (z : ComplexPoint Y) (hz : a z ∈ V),
      TauCeti.holomorphicStructureSheaf.toFun 𝓘(ℂ, Fin m → ℂ) _ (op ((Opens.map a).obj V))
        (φ.hom.app (op V) sec) ⟨z, hz⟩ = Point.evaluate V sec (Point.map (𝟙 Y) z))
    [(PresheafOfModules.pushforward φ.hom).IsRightAdjoint]
    [(SheafOfModules.pushforward φ).IsRightAdjoint]
    (hproj : «def.projective_variety» Y.left Y.hom)
    (projMap : Y.left ⟶ Proj (ComplexProjectiveSpace.UniversalGrading m))
    (hInv : TauCeti.SheafOfModules.IsInvertible
      ((Scheme.Modules.pullback projMap).obj
        (Proj.twistingSheaf (ComplexProjectiveSpace.UniversalGrading m) 1))) :
    let 𝒜 : ℕ → Submodule (ULift ℤ) (MvPolynomial (Fin (m + 1)) (ULift ℤ)) :=
      ComplexProjectiveSpace.UniversalGrading m
    let P : Type := ComplexPoint Y
    let X : TopCat.{0} := TopCat.of P
    let O := TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin m → ℂ) P
    let Ostar := (CategoryTheory.Sheaf.additiveUnitsFunctor _).obj (TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin m → ℂ) P)
    let U_proj (i : Fin (m + 1)) : (Proj 𝒜).Opens :=
      Proj.basicOpen 𝒜 (MvPolynomial.X i)
    let U_alg (i : Fin (m + 1)) : Y.left.Opens :=
      projMap ⁻¹ᵁ U_proj i
    let U (i : Fin (m + 1)) : TopologicalSpace.Opens X :=
      (Opens.map a).obj (U_alg i)
    let hX_mem (i : Fin (m + 1)) : MvPolynomial.X i ∈ 𝒜 1 :=
      (MvPolynomial.mem_homogeneousSubmodule 1 _).2
        (MvPolynomial.isHomogeneous_X (R := ULift ℤ) i)
    let O1_proj : (Proj 𝒜).Modules := Proj.twistingSheaf 𝒜 1
    let O1_alg : Y.left.Modules := (Scheme.Modules.pullback projMap).obj O1_proj
    let x_proj (i : Fin (m + 1)) : Γ(O1_proj, U_proj i) :=
      Proj.twistingSheaf.chartGenerator 1 (MvPolynomial.X i) (hX_mem i) (U_proj i) le_rfl
      let x_alg (i : Fin (m + 1)) : Γ(O1_alg, U_alg i) :=
        (((Scheme.Modules.pullbackPushforwardAdjunction projMap).unit.app O1_proj).val.app
          (op (U_proj i))) (x_proj i)
      let N : TauCeti.AlgebraicGeometry.InvertibleSheaf Y.left := ⟨O1_alg, hInv⟩
      let hPull := invertiblePullbackHolomorphicLineBundle Y m hproj N a ha φ hφ
      letI : ContMDiffVectorBundle ω ℂ (generalAnalyticLineBundle Y N).Fiber
          𝓘(ℂ, Fin m → ℂ) := Classical.choose (Classical.choose_spec hPull.2)
      let eIso := Classical.choose (Classical.choose_spec (Classical.choose_spec hPull.2))
      let L_m : P → Type := (generalAnalyticLineBundle Y N).Fiber
      let provider_class_L_m : CategoryTheory.Sheaf.H.{0, 0, 0, 0} Ostar 1 :=
        lineBundleClass m P L_m
      let class_L_m : CategoryTheory.Sheaf.H.{0, 0, 0, 0} Ostar 1 := provider_class_L_m
      -- Class characterization for any open cover and local frames
      (∀ (A : Type) (W : A → TopologicalSpace.Opens X) (hW : TopologicalSpace.IsOpenCover W)
        (e_frame : ∀ a_idx : A, LocalFrame m P L_m (W a_idx))
        (c : ∀ a_idx b_idx : A, (O.obj.obj (op (W a_idx ⊓ W b_idx)))ˣ),
        (∀ (a_idx b_idx : A) (x : (W a_idx ⊓ W b_idx : TopologicalSpace.Opens P)),
          (e_frame b_idx).toSection ⟨x.1, x.2.2⟩ =
            (TauCeti.holomorphicStructureSheaf.toFun 𝓘(ℂ, Fin m → ℂ) _ (op ((W a_idx ⊓ W b_idx : TopologicalSpace.Opens P)))
              (c a_idx b_idx).val x) • (e_frame a_idx).toSection ⟨x.1, x.2.1⟩) →
        let C_W := (CategoryTheory.cechComplexFunctor
            (C := TopologicalSpace.Opens X) (A := AddCommGrpCat.{0}) W).obj
          ((CategoryTheory.sheafToPresheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0}).obj
            Ostar)
        ∃ (z z_inv : C_W.cycles 1),
          (∀ p : Fin 2 → A,
            AddCommGrpCat.Hom.hom (C_W.iCycles 1 ≫ Limits.Pi.π _ p) z =
            Ostar.obj.map (homOfLE (le_inf
              (CategoryTheory.leOfHom (Limits.Pi.π (W ∘ p) (0 : Fin 2)))
              (CategoryTheory.leOfHom (Limits.Pi.π (W ∘ p) (1 : Fin 2))))).op
              (Additive.ofMul (c (p (0 : Fin 2)) (p (1 : Fin 2))))) ∧
          (∀ p : Fin 2 → A,
            AddCommGrpCat.Hom.hom (C_W.iCycles 1 ≫ Limits.Pi.π _ p) z_inv =
            Ostar.obj.map (homOfLE (le_inf
              (CategoryTheory.leOfHom (Limits.Pi.π (W ∘ p) (0 : Fin 2)))
              (CategoryTheory.leOfHom (Limits.Pi.π (W ∘ p) (1 : Fin 2))))).op
              (Additive.ofMul
                (α := (O.obj.obj (op (W (p (0 : Fin 2)) ⊓ W (p (1 : Fin 2)))))ˣ)
                ((c (p (0 : Fin 2)) (p (1 : Fin 2)))⁻¹))) ∧
          cechToSheafCohomologyComparison X A W hW Ostar 1
            ((C_W.homologyπ 1).hom z) = class_L_m ∧
          cechToSheafCohomologyComparison X A W hW Ostar 1
            ((C_W.homologyπ 1).hom z_inv) = -provider_class_L_m) := by
  intro 𝒜 P X O Ostar U_proj U_alg U hX_mem O1_proj O1_alg x_proj x_alg N hPull
    eIso L_m provider_class_L_m class_L_m
  haveI : T2Space (ComplexPoint Y) := Classical.choose hPull.2
  haveI : SecondCountableTopology (ComplexPoint Y) :=
    projectiveComplexPointSecondCountable Y hproj
  haveI : ContMDiffVectorBundle ω ℂ (generalAnalyticLineBundle Y
      ⟨(Scheme.Modules.pullback projMap).obj
        (Proj.twistingSheaf (ComplexProjectiveSpace.UniversalGrading m) 1), hInv⟩).Fiber
      𝓘(ℂ, Fin m → ℂ) :=
    Classical.choose (Classical.choose_spec hPull.2)
  intro A W hW e_frame c hc C_W
  exact generalFrames_aux m Y projMap hInv A W hW e_frame c hc


/-- Auxiliary standard-frame body for `standard_cocycle`. -/
private theorem standard_body_aux (m : ℕ)
    [GradedRing (ComplexProjectiveSpace.UniversalGrading m)]
    (Y : Over (Spec ↧ℂ))
    [SmoothOfRelativeDimension m Y.hom]
    (a : TopCat.of (ComplexPoint Y) ⟶ Y.left.toTopCat)
    (ha : ∀ z : ComplexPoint Y, a z = Point.underlying (Point.map (𝟙 Y) z))
    [hSite : (Opens.map a).IsContinuous (Opens.grothendieckTopology Y.left)
      (Opens.grothendieckTopology (ComplexPoint Y))]
    (φ : Y.left.ringCatSheaf ⟶
      ((Opens.map a).sheafPushforwardContinuous RingCat
        (Opens.grothendieckTopology Y.left)
        (Opens.grothendieckTopology (ComplexPoint Y))).obj
        ((sheafCompose _ (forget₂ CommRingCat RingCat)).obj
          (TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin m → ℂ) (ComplexPoint Y))))
    (hφ : ∀ (V : Y.left.Opens) (sec : Γ(Y.left, V)) (z : ComplexPoint Y) (hz : a z ∈ V),
      TauCeti.holomorphicStructureSheaf.toFun 𝓘(ℂ, Fin m → ℂ) _ (op ((Opens.map a).obj V))
        (φ.hom.app (op V) sec) ⟨z, hz⟩ = Point.evaluate V sec (Point.map (𝟙 Y) z))
    [(PresheafOfModules.pushforward φ.hom).IsRightAdjoint]
    [(SheafOfModules.pushforward φ).IsRightAdjoint]
    (hproj : «def.projective_variety» Y.left Y.hom)
    (projMap : Y.left ⟶ Proj (ComplexProjectiveSpace.UniversalGrading m))
    (hInv : TauCeti.SheafOfModules.IsInvertible
      ((Scheme.Modules.pullback projMap).obj
        (Proj.twistingSheaf (ComplexProjectiveSpace.UniversalGrading m) 1))) :
    let 𝒜 : ℕ → Submodule (ULift ℤ) (MvPolynomial (Fin (m + 1)) (ULift ℤ)) :=
      ComplexProjectiveSpace.UniversalGrading m
    let P : Type := ComplexPoint Y
    let X : TopCat.{0} := TopCat.of P
    let O := TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin m → ℂ) P
    let Ostar := (CategoryTheory.Sheaf.additiveUnitsFunctor _).obj (TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin m → ℂ) P)
    let U_proj (i : Fin (m + 1)) : (Proj 𝒜).Opens :=
      Proj.basicOpen 𝒜 (MvPolynomial.X i)
    let U_alg (i : Fin (m + 1)) : Y.left.Opens :=
      projMap ⁻¹ᵁ U_proj i
    let U (i : Fin (m + 1)) : TopologicalSpace.Opens X :=
      (Opens.map a).obj (U_alg i)
    let hX_mem (i : Fin (m + 1)) : MvPolynomial.X i ∈ 𝒜 1 :=
      (MvPolynomial.mem_homogeneousSubmodule 1 _).2
        (MvPolynomial.isHomogeneous_X (R := ULift ℤ) i)
    let O1_proj : (Proj 𝒜).Modules := Proj.twistingSheaf 𝒜 1
    let O1_alg : Y.left.Modules := (Scheme.Modules.pullback projMap).obj O1_proj
    let x_proj (i : Fin (m + 1)) : Γ(O1_proj, U_proj i) :=
      Proj.twistingSheaf.chartGenerator 1 (MvPolynomial.X i) (hX_mem i) (U_proj i) le_rfl
      let x_alg (i : Fin (m + 1)) : Γ(O1_alg, U_alg i) :=
        (((Scheme.Modules.pullbackPushforwardAdjunction projMap).unit.app O1_proj).val.app
          (op (U_proj i))) (x_proj i)
      let N : TauCeti.AlgebraicGeometry.InvertibleSheaf Y.left := ⟨O1_alg, hInv⟩
      let hPull := invertiblePullbackHolomorphicLineBundle Y m hproj N a ha φ hφ
      letI : ContMDiffVectorBundle ω ℂ (generalAnalyticLineBundle Y N).Fiber
          𝓘(ℂ, Fin m → ℂ) := Classical.choose (Classical.choose_spec hPull.2)
      let eIso := Classical.choose (Classical.choose_spec (Classical.choose_spec hPull.2))
      let L_m : P → Type := (generalAnalyticLineBundle Y N).Fiber
      let provider_class_L_m : CategoryTheory.Sheaf.H.{0, 0, 0, 0} Ostar 1 :=
        lineBundleClass m P L_m
      let class_L_m : CategoryTheory.Sheaf.H.{0, 0, 0, 0} Ostar 1 := provider_class_L_m
      -- (i) Standard nowhere-vanishing sections s_i from x_i and transition ratio x_k / x_i
      (∃ (s : ∀ i : Fin (m + 1), LocalFrame m P L_m (U i))
        (ratio : ∀ i k : Fin (m + 1), (O.obj.obj (op (U i ⊓ U k)))ˣ),
        (∀ (i : Fin (m + 1)) (z : U i),
          (s i).toSection z =
            TauCeti.holomorphicSectionSheaf.toFun 𝓘(ℂ, Fin m → ℂ) ℂ L_m
              (((SheafOfModules.pullbackPushforwardAdjunction φ).unit.app N.obj ≫
                (SheafOfModules.pushforward φ).map eIso.hom).val.app (op (U_alg i)) (x_alg i))
              z) ∧
        (∀ (i k : Fin (m + 1)) (z : (U i ⊓ U k : TopologicalSpace.Opens P)),
           TauCeti.holomorphicStructureSheaf.toFun 𝓘(ℂ, Fin m → ℂ) _ (op ((U i ⊓ U k : TopologicalSpace.Opens P)))
            (ratio i k).val z = Point.evaluate (U_alg i)
              (projMap.app (U_proj i)
                (Proj.awayToSection 𝒜 (MvPolynomial.X i)
                  (ComplexProjectiveSpace.chartCoordinate i k))) z.1) ∧
        (∀ (i k : Fin (m + 1)) (z : (U i ⊓ U k : TopologicalSpace.Opens P)),
          (s k).toSection ⟨z.1, z.2.2⟩ =
            (TauCeti.holomorphicStructureSheaf.toFun 𝓘(ℂ, Fin m → ℂ) _ (op ((U i ⊓ U k : TopologicalSpace.Opens P)))
              (ratio i k).val z) • (s i).toSection ⟨z.1, z.2.1⟩ ∧
          (s i).toSection ⟨z.1, z.2.1⟩ =
            (TauCeti.holomorphicStructureSheaf.toFun 𝓘(ℂ, Fin m → ℂ) _ (op ((U i ⊓ U k : TopologicalSpace.Opens P)))
              ((ratio i k)⁻¹).val z) • (s k).toSection ⟨z.1, z.2.2⟩) ∧
        -- (ii) Cocycle representation on any cover (W_a)_{a ∈ A} refining U_{τ(a)}
        (∀ (A : Type) (W : A → TopologicalSpace.Opens X) (hW : TopologicalSpace.IsOpenCover W)
          (τ : A → Fin (m + 1)) (hτ : ∀ a_idx : A, W a_idx ≤ U (τ a_idx)),
          let C_W := (CategoryTheory.cechComplexFunctor
              (C := TopologicalSpace.Opens X) (A := AddCommGrpCat.{0}) W).obj
            ((CategoryTheory.sheafToPresheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0}).obj
              Ostar)
          ∃ (z z_inv : C_W.cycles 1),
            (∀ p : Fin 2 → A,
              AddCommGrpCat.Hom.hom (C_W.iCycles 1 ≫ Limits.Pi.π _ p) z =
              Ostar.obj.map (homOfLE (le_inf
                ((CategoryTheory.leOfHom (Limits.Pi.π (W ∘ p) (0 : Fin 2))).trans
                  (hτ (p (0 : Fin 2))))
                ((CategoryTheory.leOfHom (Limits.Pi.π (W ∘ p) (1 : Fin 2))).trans
                  (hτ (p (1 : Fin 2)))))).op
                (Additive.ofMul (ratio (τ (p (0 : Fin 2))) (τ (p (1 : Fin 2)))))) ∧
            (∀ p : Fin 2 → A,
              AddCommGrpCat.Hom.hom (C_W.iCycles 1 ≫ Limits.Pi.π _ p) z_inv =
              Ostar.obj.map (homOfLE (le_inf
                ((CategoryTheory.leOfHom (Limits.Pi.π (W ∘ p) (0 : Fin 2))).trans
                  (hτ (p (0 : Fin 2))))
                ((CategoryTheory.leOfHom (Limits.Pi.π (W ∘ p) (1 : Fin 2))).trans
                  (hτ (p (1 : Fin 2)))))).op
                (Additive.ofMul
                  (α := (O.obj.obj (op (U (τ (p (0 : Fin 2))) ⊓ U (τ (p (1 : Fin 2))))))ˣ)
                  ((ratio (τ (p (0 : Fin 2))) (τ (p (1 : Fin 2))))⁻¹))) ∧
            cechToSheafCohomologyComparison X A W hW Ostar 1
              ((C_W.homologyπ 1).hom z) = class_L_m ∧
            cechToSheafCohomologyComparison X A W hW Ostar 1
              ((C_W.homologyπ 1).hom z_inv) = -provider_class_L_m)) := by
  intro 𝒜 P X O Ostar U_proj U_alg U hX_mem O1_proj O1_alg x_proj x_alg N hPull
    eIso L_m provider_class_L_m class_L_m
  haveI : T2Space (ComplexPoint Y) := Classical.choose hPull.2
  haveI : SecondCountableTopology (ComplexPoint Y) :=
    projectiveComplexPointSecondCountable Y hproj
  have he := (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hPull.2))).1.1
  haveI : ContMDiffVectorBundle ω ℂ (generalAnalyticLineBundle Y
      ⟨(Scheme.Modules.pullback projMap).obj
        (Proj.twistingSheaf (ComplexProjectiveSpace.UniversalGrading m) 1), hInv⟩).Fiber
      𝓘(ℂ, Fin m → ℂ) :=
    Classical.choose (Classical.choose_spec hPull.2)
  haveI : (PresheafOfModules.pushforward φ.hom).IsRightAdjoint :=
    PresheafOfModules.instIsRightAdjointPushforward _
  haveI : (SheafOfModules.pushforward φ).IsRightAdjoint :=
    SheafOfModules.instIsRightAdjointPushforward φ
  obtain ⟨s, ratio, hs, hB, hC, hspec⟩ := standardFrames_aux m Y a ha φ hφ projMap hInv eIso he
  refine ⟨s, ratio, hs, hB, hC, ?_⟩
  exact standardFrames_refinement_aux m Y a projMap hInv s ratio hspec


/-- For every integer `m ≥ 0`, let `ℙ^m(ℂ)` be complex projective space with homogeneous
coordinates `x_0, …, x_m`, let `O^*` be its sheaf of nowhere-vanishing holomorphic functions, and
for `0 ≤ i ≤ m` let `U_i = {x_i ≠ 0}` be the standard open subset of `ℙ^m(ℂ)`. Let `L_m` be the
holomorphic line bundle on `ℙ^m(ℂ)` associated to the Serre twisting sheaf `O_{ℙ^m}(1)` (its
analytification), with class `[L_m] ∈ H^1(ℙ^m(ℂ), O^*)`, where a holomorphic line bundle with
nowhere-vanishing local holomorphic sections `e_a` on an open cover `(W_a)_{a ∈ A}` has class equal
to the image in `H^1(ℙ^m(ℂ), O^*)` of the Čech 1-cocycle `(e_b / e_a)_{a, b}` in `O^*(W_a ∩ W_b)`
(for the Čech-to-sheaf comparison, whose total differential is `d_Cech + (-1)^p d_I`, the direct
cocycle is represented by `-d_I t` in degree one, matching the frame extension defining
`HodgeAtoms.lineBundleClass`; hence `[L_m] = lineBundleClass m P L_m` in additive sheaf cohomology,
while the reciprocal cocycle `(c_{a b}⁻¹)_{a, b}` maps to `- lineBundleClass m P L_m`).
Then (i) for each `i` the degree-one coordinate `x_i` defines a nowhere-vanishing holomorphic
section `s_i` of `L_m` over `U_i`, and on `U_i ∩ U_k` one has `s_k = (x_k / x_i) s_i`, where
`x_k / x_i` is the nowhere-vanishing holomorphic function `[x] ↦ x_k / x_i` on `U_i ∩ U_k`; and
(ii) consequently, for every open cover `(W_a)_{a ∈ A}` of `ℙ^m(ℂ)`, with `W_a` allowed to be
empty, and every map `τ : A → {0, …, m}` with `W_a ⊆ U_{τ(a)}` for all `a`, the class `[L_m]` is
the image in `H^1(ℙ^m(ℂ), O^*)` of the Čech 1-cocycle `g_{a b} = (x_{τ(b)} / x_{τ(a)})` restricted
to `W_a ∩ W_b` (and the reciprocal cocycle `(x_{τ(b)} / x_{τ(a)})⁻¹` maps to
`- lineBundleClass m P L_m`). -/
@[blueprint "ROOT.low_degree_hodge_classes.hyperplane_powers_nonzero.intersection_number.projective_space_degree.hyperplane_restriction.line_bundle_pullback.standard_cocycle"]
theorem standard_cocycle (m : ℕ) :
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
    let φ_comm := Classical.choose (exists_pointwiseEvaluationSheafMorphism Y m)
    let φ : Y.left.ringCatSheaf ⟶
        ((Opens.map a).sheafPushforwardContinuous RingCat
          (Opens.grothendieckTopology Y.left)
          (Opens.grothendieckTopology P)).obj
          ((sheafCompose _ (forget₂ CommRingCat RingCat)).obj O) :=
      (sheafCompose _ (forget₂ CommRingCat RingCat)).map φ_comm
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
    let hX_mem (i : Fin (m + 1)) : MvPolynomial.X i ∈ 𝒜 1 :=
      (MvPolynomial.mem_homogeneousSubmodule 1 _).2
        (MvPolynomial.isHomogeneous_X (R := ULift ℤ) i)
    let O1_proj : (Proj 𝒜).Modules := Proj.twistingSheaf 𝒜 1
    let O1_alg : Y.left.Modules := (Scheme.Modules.pullback projMap).obj O1_proj
    let x_proj (i : Fin (m + 1)) : Γ(O1_proj, U_proj i) :=
      Proj.twistingSheaf.chartGenerator 1 (MvPolynomial.X i) (hX_mem i) (U_proj i) le_rfl
    ∃ (hproj : «def.projective_variety» Y.left Y.hom)
      (hInv : TauCeti.SheafOfModules.IsInvertible (R := Y.left.ringCatSheaf) O1_alg)
      (ha : ∀ z : P, a z = Point.underlying (Point.map (𝟙 Y) z))
      (hφ : ∀ (V : Y.left.Opens) (sec : Γ(Y.left, V)) (z : P) (hz : a z ∈ V),
        TauCeti.holomorphicStructureSheaf.toFun 𝓘(ℂ, Fin m → ℂ) _ (op ((Opens.map a).obj V))
          (φ.hom.app (op V) sec) ⟨z, hz⟩ = Point.evaluate V sec (Point.map (𝟙 Y) z)),
      let x_alg (i : Fin (m + 1)) : Γ(O1_alg, U_alg i) :=
        (((Scheme.Modules.pullbackPushforwardAdjunction projMap).unit.app O1_proj).val.app
          (op (U_proj i))) (x_proj i)
      let N : TauCeti.AlgebraicGeometry.InvertibleSheaf Y.left := ⟨O1_alg, hInv⟩
      let hPull := invertiblePullbackHolomorphicLineBundle Y m hproj N a ha φ hφ
      letI : ContMDiffVectorBundle ω ℂ (generalAnalyticLineBundle Y N).Fiber
          𝓘(ℂ, Fin m → ℂ) := Classical.choose (Classical.choose_spec hPull.2)
      let eIso := Classical.choose (Classical.choose_spec (Classical.choose_spec hPull.2))
      let L_m : P → Type := (generalAnalyticLineBundle Y N).Fiber
      let provider_class_L_m : CategoryTheory.Sheaf.H.{0, 0, 0, 0} Ostar 1 :=
        lineBundleClass m P L_m
      let class_L_m : CategoryTheory.Sheaf.H.{0, 0, 0, 0} Ostar 1 := provider_class_L_m
      -- Class characterization for any open cover and local frames
      (∀ (A : Type) (W : A → TopologicalSpace.Opens X) (hW : TopologicalSpace.IsOpenCover W)
        (e_frame : ∀ a_idx : A, LocalFrame m P L_m (W a_idx))
        (c : ∀ a_idx b_idx : A, (O.obj.obj (op (W a_idx ⊓ W b_idx)))ˣ),
        (∀ (a_idx b_idx : A) (x : (W a_idx ⊓ W b_idx : TopologicalSpace.Opens P)),
          (e_frame b_idx).toSection ⟨x.1, x.2.2⟩ =
            (TauCeti.holomorphicStructureSheaf.toFun 𝓘(ℂ, Fin m → ℂ) _ (op ((W a_idx ⊓ W b_idx : TopologicalSpace.Opens P)))
              (c a_idx b_idx).val x) • (e_frame a_idx).toSection ⟨x.1, x.2.1⟩) →
        let C_W := (CategoryTheory.cechComplexFunctor
            (C := TopologicalSpace.Opens X) (A := AddCommGrpCat.{0}) W).obj
          ((CategoryTheory.sheafToPresheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0}).obj
            Ostar)
        ∃ (z z_inv : C_W.cycles 1),
          (∀ p : Fin 2 → A,
            AddCommGrpCat.Hom.hom (C_W.iCycles 1 ≫ Limits.Pi.π _ p) z =
            Ostar.obj.map (homOfLE (le_inf
              (CategoryTheory.leOfHom (Limits.Pi.π (W ∘ p) (0 : Fin 2)))
              (CategoryTheory.leOfHom (Limits.Pi.π (W ∘ p) (1 : Fin 2))))).op
              (Additive.ofMul (c (p (0 : Fin 2)) (p (1 : Fin 2))))) ∧
          (∀ p : Fin 2 → A,
            AddCommGrpCat.Hom.hom (C_W.iCycles 1 ≫ Limits.Pi.π _ p) z_inv =
            Ostar.obj.map (homOfLE (le_inf
              (CategoryTheory.leOfHom (Limits.Pi.π (W ∘ p) (0 : Fin 2)))
              (CategoryTheory.leOfHom (Limits.Pi.π (W ∘ p) (1 : Fin 2))))).op
              (Additive.ofMul
                (α := (O.obj.obj (op (W (p (0 : Fin 2)) ⊓ W (p (1 : Fin 2)))))ˣ)
                ((c (p (0 : Fin 2)) (p (1 : Fin 2)))⁻¹))) ∧
          cechToSheafCohomologyComparison X A W hW Ostar 1
            ((C_W.homologyπ 1).hom z) = class_L_m ∧
          cechToSheafCohomologyComparison X A W hW Ostar 1
            ((C_W.homologyπ 1).hom z_inv) = -provider_class_L_m) ∧
      -- (i) Standard nowhere-vanishing sections s_i from x_i and transition ratio x_k / x_i
      (∃ (s : ∀ i : Fin (m + 1), LocalFrame m P L_m (U i))
        (ratio : ∀ i k : Fin (m + 1), (O.obj.obj (op (U i ⊓ U k)))ˣ),
        (∀ (i : Fin (m + 1)) (z : U i),
          (s i).toSection z =
            TauCeti.holomorphicSectionSheaf.toFun 𝓘(ℂ, Fin m → ℂ) ℂ L_m
              (((SheafOfModules.pullbackPushforwardAdjunction φ).unit.app N.obj ≫
                (SheafOfModules.pushforward φ).map eIso.hom).val.app (op (U_alg i)) (x_alg i))
              z) ∧
        (∀ (i k : Fin (m + 1)) (z : (U i ⊓ U k : TopologicalSpace.Opens P)),
           TauCeti.holomorphicStructureSheaf.toFun 𝓘(ℂ, Fin m → ℂ) _ (op ((U i ⊓ U k : TopologicalSpace.Opens P)))
            (ratio i k).val z = Point.evaluate (U_alg i)
              (projMap.app (U_proj i)
                (Proj.awayToSection 𝒜 (MvPolynomial.X i)
                  (ComplexProjectiveSpace.chartCoordinate i k))) z.1) ∧
        (∀ (i k : Fin (m + 1)) (z : (U i ⊓ U k : TopologicalSpace.Opens P)),
          (s k).toSection ⟨z.1, z.2.2⟩ =
            (TauCeti.holomorphicStructureSheaf.toFun 𝓘(ℂ, Fin m → ℂ) _ (op ((U i ⊓ U k : TopologicalSpace.Opens P)))
              (ratio i k).val z) • (s i).toSection ⟨z.1, z.2.1⟩ ∧
          (s i).toSection ⟨z.1, z.2.1⟩ =
            (TauCeti.holomorphicStructureSheaf.toFun 𝓘(ℂ, Fin m → ℂ) _ (op ((U i ⊓ U k : TopologicalSpace.Opens P)))
              ((ratio i k)⁻¹).val z) • (s k).toSection ⟨z.1, z.2.2⟩) ∧
        -- (ii) Cocycle representation on any cover (W_a)_{a ∈ A} refining U_{τ(a)}
        (∀ (A : Type) (W : A → TopologicalSpace.Opens X) (hW : TopologicalSpace.IsOpenCover W)
          (τ : A → Fin (m + 1)) (hτ : ∀ a_idx : A, W a_idx ≤ U (τ a_idx)),
          let C_W := (CategoryTheory.cechComplexFunctor
              (C := TopologicalSpace.Opens X) (A := AddCommGrpCat.{0}) W).obj
            ((CategoryTheory.sheafToPresheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0}).obj
              Ostar)
          ∃ (z z_inv : C_W.cycles 1),
            (∀ p : Fin 2 → A,
              AddCommGrpCat.Hom.hom (C_W.iCycles 1 ≫ Limits.Pi.π _ p) z =
              Ostar.obj.map (homOfLE (le_inf
                ((CategoryTheory.leOfHom (Limits.Pi.π (W ∘ p) (0 : Fin 2))).trans
                  (hτ (p (0 : Fin 2))))
                ((CategoryTheory.leOfHom (Limits.Pi.π (W ∘ p) (1 : Fin 2))).trans
                  (hτ (p (1 : Fin 2)))))).op
                (Additive.ofMul (ratio (τ (p (0 : Fin 2))) (τ (p (1 : Fin 2)))))) ∧
            (∀ p : Fin 2 → A,
              AddCommGrpCat.Hom.hom (C_W.iCycles 1 ≫ Limits.Pi.π _ p) z_inv =
              Ostar.obj.map (homOfLE (le_inf
                ((CategoryTheory.leOfHom (Limits.Pi.π (W ∘ p) (0 : Fin 2))).trans
                  (hτ (p (0 : Fin 2))))
                ((CategoryTheory.leOfHom (Limits.Pi.π (W ∘ p) (1 : Fin 2))).trans
                  (hτ (p (1 : Fin 2)))))).op
                (Additive.ofMul
                  (α := (O.obj.obj (op (U (τ (p (0 : Fin 2))) ⊓ U (τ (p (1 : Fin 2))))))ˣ)
                  ((ratio (τ (p (0 : Fin 2))) (τ (p (1 : Fin 2))))⁻¹))) ∧
            cechToSheafCohomologyComparison X A W hW Ostar 1
              ((C_W.homologyπ 1).hom z) = class_L_m ∧
            cechToSheafCohomologyComparison X A W hW Ostar 1
              ((C_W.homologyπ 1).hom z_inv) = -provider_class_L_m)) := by
  -- After intro, names shadow as:
  --   Y = Over; X = map a; a = O; O = φ_comm choose; Ostar = φ (RingCat);
  --   φ_comm = projMap; φ = U_proj opens; U_proj = O1_proj; U_alg = O1_alg;
  --   U = x_proj; ComplexPoint Y is the complex-point type.
  intro 𝒜 Y _ P X a _ O Ostar φ_comm φ _ _ projMap U_proj U_alg U
  -- Restore SmoothOfRelativeDimension for ChartedSpace / exists_pointwiseEvaluation.
  haveI : SmoothOfRelativeDimension m Y.hom := projective_space_smooth_relative_dimension m
  -- (0a) projective variety
  have hproj : «def.projective_variety» Y.left Y.hom :=
    projectiveSpace_is_projective_variety m
  -- (0b) invertibility (U_alg = O1_alg, U_proj = O1_proj, φ_comm = projMap)
  have hInv : TauCeti.SheafOfModules.IsInvertible U_alg := by
    have : TauCeti.SheafOfModules.IsInvertible U_proj :=
      AlgebraicGeometry.Proj.isInvertible_twistingSheaf_polynomial (n := (1 : ℤ))
    exact TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible_pullback φ_comm U_proj
  -- (0c) underlying-point identity (X = map a)
  have ha : ∀ z : ComplexPoint Y, (ConcreteCategory.hom X) z =
      (Point.map (𝟙 Y) z).underlying := by
    intro z
    change Point.underlying z = (Point.map (𝟙 Y) z).underlying
    rw [Point.map_id]
  -- (0d) pointwise evaluation (Ostar = φ = forget₂.map O, O = Classical.choose).
  -- Pattern from unit_analytification_isomorphism: identify forget₂ component, then choose_spec.
  have hφ :
      ∀ (V : Y.left.Opens) (sec : Γ(Y.left, V)) (z : ComplexPoint Y)
        (hz : (ConcreteCategory.hom X) z ∈ V),
      TauCeti.holomorphicStructureSheaf.toFun 𝓘(ℂ, Fin m → ℂ) (ComplexPoint Y)
        (op ((Opens.map X).obj V))
        ((ConcreteCategory.hom (Ostar.hom.app (op V))) sec) ⟨z, hz⟩ =
        Point.evaluate V sec (Point.map (𝟙 Y) z) := by
    intro V sec z hz
    have hz0 : Point.underlying z ∈ V := by
      simpa [X] using hz
    have hsec :
        (ConcreteCategory.hom (Ostar.hom.app (op V))) sec =
          (ConcreteCategory.hom (O.hom.app (op V))) sec := by
      change ((forget₂ CommRingCat RingCat).map (O.hom.app (op V))).hom sec =
        (O.hom.app (op V)).hom sec
      rw [CommRingCat.forgetToRingCat_map_hom]
    have hto :=
      Classical.choose_spec (exists_pointwiseEvaluationSheafMorphism Y m) V sec z hz0
    rw [← hsec] at hto
    rw [Point.map_id]
    exact hto
  haveI : (Opens.map X).IsContinuous (Opens.grothendieckTopology Y.left)
      (Opens.grothendieckTopology (ComplexPoint Y)) :=
    Functor.isContinuous_of_coverPreserving
      (compatiblePreserving_opens_map X) (coverPreserving_opens_map X)
  haveI : (PresheafOfModules.pushforward Ostar.hom).IsRightAdjoint :=
    PresheafOfModules.instIsRightAdjointPushforward _
  haveI : (SheafOfModules.pushforward Ostar).IsRightAdjoint :=
    SheafOfModules.instIsRightAdjointPushforward Ostar
  letI : GradedRing (ComplexProjectiveSpace.UniversalGrading m) :=
    MvPolynomial.gradedAlgebra
  refine ⟨hproj, hInv, ha, hφ, ?_, ?_⟩
  · exact general_body_aux m Y X ha Ostar hφ hproj φ_comm hInv
  · exact standard_body_aux m Y X ha Ostar hφ hproj φ_comm hInv
end HodgeAtoms

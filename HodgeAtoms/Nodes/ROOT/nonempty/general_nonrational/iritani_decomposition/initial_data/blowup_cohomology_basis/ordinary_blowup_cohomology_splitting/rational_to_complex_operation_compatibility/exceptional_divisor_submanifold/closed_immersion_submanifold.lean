module

public meta import HodgeAtoms.Blueprint.Attr
public import Hironaka.Manifold.FiniteSuccession.Restrict.Bundle
public import HodgeConjecture.Definitions.AlgebraicGeometry.ComplexPoint.Basic
import Mathlib.AlgebraicGeometry.Modules.Sheaf
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.Analysis.InnerProductSpace.Basic
public import TauCeti.Topology.PureDimension
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.blowup_cohomology_basis.ordinary_blowup_cohomology_splitting.rational_to_complex_operation_compatibility.exceptional_divisor_submanifold.closed_immersion_submanifold.jacobian_manifold_charts
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.blowup_cohomology_basis.ordinary_blowup_cohomology_splitting.rational_to_complex_operation_compatibility.exceptional_divisor_submanifold.closed_immersion_submanifold.closed_immersion_topology
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.blowup_cohomology_basis.ordinary_blowup_cohomology_splitting.rational_to_complex_operation_compatibility.exceptional_divisor_submanifold.closed_immersion_submanifold.adapted_coordinates
import HodgeAtoms.Nodes.def.general_analytic_line_bundle_of_invertible_sheaf
import HodgeAtoms.Nodes.def.iritani.closed_immersion_complex_points_smooth_embedding
public import Hironaka.Manifold.Submanifold.Manifold
public import Hironaka.Manifold.Submanifold.Charts
public import Hironaka.Scheme.Defs
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ClosedImmersion.AnalyticLeftInverse
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.Basic
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.Manifold
public import TauCeti.AlgebraicGeometry.Morphisms.Smooth.PureRelativeDimension
public import TauCeti.AlgebraicGeometry.Modules.Differentials.Stalk
public import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Stalk
public import TauCeti.AlgebraicGeometry.Modules.Differentials.Quasicoherent
public import TauCeti.AlgebraicGeometry.Modules.Stalk
public import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.Analysis.Analytic.Composition
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.ProjectiveCompact
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finsupp.Interval
public import Mathlib.GroupTheory.Complement
public import Mathlib.Topology.Instances.ENat
public import TauCeti.RingTheory.Ideal.AssociatedGraded

public section

open CategoryTheory AlgebraicGeometry Manifold Topology
open scoped Topology ContDiff TensorProduct

namespace HodgeAtoms

/--
For a separated finite-type smooth complex scheme `Y` of pure dimension `m`, and a smooth
closed subscheme `W` of pure dimension `m - c`, the actual analytic complex points carry their
canonical Hausdorff complex-manifold structures. The closed immersion induces a holomorphic
embedding, and its image is a closed complex submanifold of codimension `c`, with the structure
induced from the ambient manifold agreeing with that of `W(ℂ)`. If `Y` is proper over `ℂ`, both
analytic spaces are compact.

The submanifold conclusion uses Hironaka's exact `Manifold.IsClosedSubmanifold` parameterization:
closedness together with a maximal-atlas chart at each image point and an embedding of `Fin c`
into the ambient coordinate indices whose coordinates vanish exactly on the image. -/
@[blueprint "ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.blowup_cohomology_basis.ordinary_blowup_cohomology_splitting.rational_to_complex_operation_compatibility.exceptional_divisor_submanifold.closed_immersion_submanifold"]
theorem closed_immersion_submanifold
    (Y W : Over (Spec ↧ℂ)) (i : W ⟶ Y) (m c : ℕ)
    [IsSeparated Y.hom] [LocallyOfFiniteType Y.hom] [QuasiCompact Y.hom]
    [Smooth Y.hom] [Smooth W.hom] [IsClosedImmersion i.left]
    (hcm : c ≤ m)
    (hY : TauCeti.IsPureDimensional m Y.left)
    (hW : TauCeti.IsPureDimensional (m - c) W.left) :
    (∃ (hT2Y : @T2Space (ComplexPoint Y) Point.analyticTopology),
      letI := hT2Y
      ∃ (hSCY : @SecondCountableTopology (ComplexPoint Y) Point.analyticTopology),
        letI := hSCY
        ∃ (hT2W : @T2Space (ComplexPoint W) Point.analyticTopology),
          letI := hT2W
          ∃ (hSCW : @SecondCountableTopology (ComplexPoint W) Point.analyticTopology),
            letI := hSCW
            ∃ (hWchart : ChartedSpace (Fin (m - c) → ℂ) (ComplexPoint W)),
      letI := hWchart
      Nonempty (IsManifold 𝓘(ℂ, Fin (m - c) → ℂ) (⊤ : WithTop ℕ∞) (ComplexPoint W)) ∧
      (∀ (φ : OpenPartialHomeomorph (ComplexPoint W) (Fin (m - c) → ℂ)),
        φ ∈ IsManifold.maximalAtlas 𝓘(ℂ, Fin (m - c) → ℂ) (⊤ : WithTop ℕ∞) (ComplexPoint W) →
        ∀ {w : Fin (m - c) → ℂ}, w ∈ φ.target →
          ∀ (U : W.left.Opens) (s : Γ(W.left, U)), φ.symm w ∈ Point.overOpen U →
            AnalyticAt ℂ (fun v ↦ Point.evaluate U s (φ.symm v)) w) ∧
      ∃ (hYchart : ChartedSpace (Fin m → ℂ) (ComplexPoint Y)),
        letI := hYchart
        IsManifold 𝓘(ℂ, Fin m → ℂ) (⊤ : WithTop ℕ∞) (ComplexPoint Y) ∧
        (∀ (φ : OpenPartialHomeomorph (ComplexPoint Y) (Fin m → ℂ)),
          φ ∈ IsManifold.maximalAtlas 𝓘(ℂ, Fin m → ℂ) (⊤ : WithTop ℕ∞) (ComplexPoint Y) →
          ∀ {w : Fin m → ℂ}, w ∈ φ.target →
            ∀ (U : Y.left.Opens) (s : Γ(Y.left, U)), φ.symm w ∈ Point.overOpen U →
              AnalyticAt ℂ (fun v ↦ Point.evaluate U s (φ.symm v)) w) ∧
        IsClosedEmbedding (Point.map i : ComplexPoint W → ComplexPoint Y) ∧
        ∃ (hS : Manifold.IsClosedSubmanifold (ContinuousLinearEquiv.refl ℂ (Fin m → ℂ))
          (Set.range (Point.map i : ComplexPoint W → ComplexPoint Y)) c),
        letI : ChartedSpace (Fin (m - c) → ℂ)
            (Set.range (Point.map i : ComplexPoint W → ComplexPoint Y)) := hS.chartedSpace
        letI : IsManifold 𝓘(ℂ, Fin (m - c) → ℂ) ⊤
            (Set.range (Point.map i : ComplexPoint W → ComplexPoint Y)) := hS.isManifold'
        ∃ (e : ComplexPoint W ≃ₜ Set.range (Point.map i : ComplexPoint W → ComplexPoint Y)),
          (∀ z, (e z).1 = Point.map i z) ∧
          ContMDiff 𝓘(ℂ, Fin (m - c) → ℂ) 𝓘(ℂ, Fin (m - c) → ℂ) (⊤ : WithTop ℕ∞) e ∧
          ContMDiff 𝓘(ℂ, Fin (m - c) → ℂ) 𝓘(ℂ, Fin (m - c) → ℂ) (⊤ : WithTop ℕ∞) e.symm ∧
        (∀ (φW : OpenPartialHomeomorph (ComplexPoint W) (Fin (m - c) → ℂ))
            (φY : OpenPartialHomeomorph (ComplexPoint Y) (Fin m → ℂ)),
          φW ∈ IsManifold.maximalAtlas 𝓘(ℂ, Fin (m - c) → ℂ) (⊤ : WithTop ℕ∞) (ComplexPoint W) →
          φY ∈ IsManifold.maximalAtlas 𝓘(ℂ, Fin m → ℂ) (⊤ : WithTop ℕ∞) (ComplexPoint Y) →
          ∀ z ∈ φW.source, Point.map i z ∈ φY.source →
            AnalyticAt ℂ (fun v ↦ φY (Point.map i (φW.symm v))) (φW z)) ∧
        (Module.finrank ℝ (Fin m → ℂ) = 2 * m) ∧
        (Module.finrank ℝ (Fin (m - c) → ℂ) = 2 * (m - c)) ∧
        (Module.finrank ℝ (Fin m → ℂ) - Module.finrank ℝ (Fin (m - c) → ℂ) = 2 * c) ∧
        (∀ [IsProper Y.hom],
          @CompactSpace (ComplexPoint Y) Point.analyticTopology ∧
          @CompactSpace (ComplexPoint W) Point.analyticTopology)) := by
  -- Smooth relative dimensions, derived from the pure-dimensionality hypotheses.
  have hdimY : topologicalKrullDim Y.left ≤ ((m : WithBot ℕ∞)) := by
    rw [TauCeti.topologicalKrullDim_eq_iSup_irreducibleComponents Y.left]
    exact iSup_le fun C ↦ (TauCeti.isPureDimensional_iff.mp hY C.val C.2).le
  have hdimW : topologicalKrullDim W.left ≤ ((m - c : ℕ) : WithBot ℕ∞) := by
    rw [TauCeti.topologicalKrullDim_eq_iSup_irreducibleComponents W.left]
    exact iSup_le fun C ↦ (TauCeti.isPureDimensional_iff.mp hW C.val C.2).le
  have hRdimY := (TauCeti.AlgebraicGeometry.relativeDimensionLE_iff_of_field Y.hom).mpr hdimY
  have hRdimW := (TauCeti.AlgebraicGeometry.relativeDimensionLE_iff_of_field W.hom).mpr hdimW
  have hPRdimY :=
    (TauCeti.AlgebraicGeometry.pureRelativeDimension_iff_of_field Y.hom).mpr ⟨hRdimY, hY⟩
  have hPRdimW :=
    (TauCeti.AlgebraicGeometry.pureRelativeDimension_iff_of_field W.hom).mpr ⟨hRdimW, hW⟩
  have hSRdimY : AlgebraicGeometry.SmoothOfRelativeDimension m Y.hom :=
    (TauCeti.AlgebraicGeometry.smoothOfRelativeDimension_iff_smooth_and_pureRelativeDimension
      Y.hom).mpr ⟨inferInstance, hPRdimY⟩
  have hSRdimW : AlgebraicGeometry.SmoothOfRelativeDimension (m - c) W.hom :=
    (TauCeti.AlgebraicGeometry.smoothOfRelativeDimension_iff_smooth_and_pureRelativeDimension
      W.hom).mpr ⟨inferInstance, hPRdimW⟩
  -- Instances for `W.hom = i.left ≫ Y.hom`.
  have hWeq : W.hom = i.left ≫ Y.hom := (Over.w i).symm
  have hQC_comp : QuasiCompact (i.left ≫ Y.hom) := inferInstance
  have hLFT_comp : LocallyOfFiniteType (i.left ≫ Y.hom) := inferInstance
  have hSep_comp : IsSeparated (i.left ≫ Y.hom) := inferInstance
  have hComp_sm : Smooth (i.left ≫ Y.hom) := hWeq ▸ inferInstanceAs (Smooth W.hom)
  have : QuasiCompact W.hom := hWeq.symm ▸ hQC_comp
  have : LocallyOfFiniteType W.hom := hWeq.symm ▸ hLFT_comp
  have : IsSeparated W.hom := hWeq.symm ▸ hSep_comp
  have : AlgebraicGeometry.FiniteType Y.hom := ⟨⟩
  have : AlgebraicGeometry.FiniteType (i.left ≫ Y.hom) := ⟨⟩
  -- The analytic embedding.
  have hSE := HodgeAtoms.closedImmersion_complexPoint_isSmoothEmbedding (X := Y) (Z := W) i m (m - c)
  have hFM : ContMDiff 𝓘(ℂ, Fin (m - c) → ℂ) 𝓘(ℂ, Fin m → ℂ) (⊤ : WithTop ℕ∞)
      (Point.map i : ComplexPoint W → ComplexPoint Y) := hSE.contMDiff
  have hJacY := jacobian_manifold_charts Y m
  obtain ⟨hT2Y, -, -, -, hCompY⟩ := hJacY
  have hJacW := jacobian_manifold_charts W (m - c)
  obtain ⟨hT2W, -, -, -, hCompW⟩ := hJacW
  have hSCY := generalAnalyticLineBundle_finite_type_second_countable Y
  have hSCW := generalAnalyticLineBundle_finite_type_second_countable W
  have hTop := HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.blowup_cohomology_basis.ordinary_blowup_cohomology_splitting.rational_to_complex_operation_compatibility.exceptional_divisor_submanifold.closed_immersion_submanifold.closed_immersion_topology
    (Y := Y) (W := W) i
  have hAnalytic : ∀ (X : Over (Spec ↧ℂ)) (d : ℕ)
      [SmoothOfRelativeDimension d X.hom]
      (φ : OpenPartialHomeomorph (ComplexPoint X) (Fin d → ℂ)),
      φ ∈ IsManifold.maximalAtlas 𝓘(ℂ, Fin d → ℂ) (⊤ : WithTop ℕ∞) (ComplexPoint X) →
      ∀ {w : Fin d → ℂ}, w ∈ φ.target →
        ∀ (U : X.left.Opens) (s : Γ(X.left, U)), φ.symm w ∈ Point.overOpen U →
          AnalyticAt ℂ (fun v ↦ Point.evaluate U s (φ.symm v)) w := by
    intro X d _ φ hφ w hw U s hz
    set z := φ.symm w with hzdef
    have hzmem : z ∈ Point.overOpen U := hz
    have hLz : (ComplexPoint.localChart X d z) ∈
        IsManifold.maximalAtlas 𝓘(ℂ, Fin d → ℂ) (⊤ : WithTop ℕ∞) (ComplexPoint X) :=
      IsManifold.chart_mem_maximalAtlas z
    have hcd : ContDiffOn ℂ ω ((ComplexPoint.localChart X d z) ∘ φ.symm)
        (φ.target ∩ φ.symm ⁻¹' (ComplexPoint.localChart X d z).source) :=
      Manifold.contDiffOn_chartChange hφ hLz
    have hnhds : φ.target ∩ φ.symm ⁻¹' (ComplexPoint.localChart X d z).source ∈ 𝓝 w :=
      Filter.inter_mem (φ.open_target.mem_nhds hw)
        (φ.continuousAt_symm hw ((ComplexPoint.localChart X d z).open_source.mem_nhds
          (ComplexPoint.mem_localChart_source X d z)))
    have hA : AnalyticAt ℂ ((ComplexPoint.localChart X d z) ∘ φ.symm) w :=
      (hcd.contDiffAt hnhds).analyticAt
    have hB : AnalyticAt ℂ
        (fun v ↦ Point.evaluate U s ((ComplexPoint.localChart X d z).symm v))
        ((ComplexPoint.localChart X d z) z) :=
      ComplexPoint.analyticAt_localChart_symm_evaluate X d z
        ((ComplexPoint.localChart X d z).map_source (ComplexPoint.mem_localChart_source X d z))
        U s (by
          rw [(ComplexPoint.localChart X d z).left_inv
            (ComplexPoint.mem_localChart_source X d z)]
          exact hzmem)
    have hy : ((ComplexPoint.localChart X d z) ∘ φ.symm) w = (ComplexPoint.localChart X d z) z := by
      rw [Function.comp_apply, hzdef]
    have hcomp := hB.comp_of_eq hA hy
    refine hcomp.congr ?_
    filter_upwards [hnhds] with v hv
    rw [Function.comp_apply, Function.comp_apply, (ComplexPoint.localChart X d z).left_inv hv.2]
  have hS : Manifold.IsClosedSubmanifold
      (ContinuousLinearEquiv.refl ℂ (Fin m → ℂ))
      (Set.range (Point.map i : ComplexPoint W → ComplexPoint Y)) c := by
    refine ⟨hTop.1.isClosed_range, ?_⟩
    intro a ha
    obtain ⟨w, hw⟩ := ha
    subst hw
    letI : Y.left.Over (Spec ↧ℂ) := ⟨Y.hom⟩
    letI : W.left.Over (Spec ↧ℂ) := ⟨W.hom⟩
    letI := hT2Y
    have hp : w.left ≫ i.left ≫ Y.hom = 𝟙 (Spec ↧ℂ) := by
      rw [Over.w i]
      exact Over.w w
    obtain ⟨U, hUmem, F, hFbasis, hFideal, -⟩ :=
      adapted_coordinates Y.left W.left Y.hom i.left w.left hp m c hcm hY hW
    -- Evaluation on sections is a ring homomorphism in the section argument.
    have heval0 (V : Y.left.Opens) (z : ComplexPoint Y) :
        Point.evaluate V (0 : Γ(Y.left, V)) z = 0 := by
      by_cases hz : z.underlying ∈ V
      · rw [Point.evaluate, dite_eq_left hz, map_zero, map_zero]
      · rw [Point.evaluate, dite_eq_right hz]
    have heval_mul (V : Y.left.Opens) (s t : Γ(Y.left, V)) (z : ComplexPoint Y) :
        Point.evaluate V (s * t) z = Point.evaluate V s z * Point.evaluate V t z := by
      by_cases hz : z.underlying ∈ V
      · rw [Point.evaluate, dite_eq_left hz, Point.evaluate, dite_eq_left hz,
          Point.evaluate, dite_eq_left hz, map_mul, map_mul]
      · rw [Point.evaluate, dite_eq_right hz, Point.evaluate, dite_eq_right hz,
          Point.evaluate, dite_eq_right hz, mul_zero]
    have heval_add (V : Y.left.Opens) (s t : Γ(Y.left, V)) (z : ComplexPoint Y) :
        Point.evaluate V (s + t) z = Point.evaluate V s z + Point.evaluate V t z := by
      by_cases hz : z.underlying ∈ V
      · rw [Point.evaluate, dite_eq_left hz, Point.evaluate, dite_eq_left hz,
          Point.evaluate, dite_eq_left hz, map_add, map_add]
      · rw [Point.evaluate, dite_eq_right hz, Point.evaluate, dite_eq_right hz,
          Point.evaluate, dite_eq_right hz, add_zero]
    have hyU' : (Point.map i w).underlying ∈ U.1 := hUmem
    -- The canonical algebra structure on the stalk, identified with the transported one.
    have hAlg :
        @RingHom.toAlgebra ℂ (Y.left.presheaf.stalk (Point.map i w).underlying) _ _
          ((Y.left.presheaf.germ ⊤ (Point.map i w).underlying trivial).hom.comp
            (@algebraMap ℂ Γ(Y.left, ⊤) _ _ (overSpecAlgebra Y ⊤)))
          = Scheme.stalkBaseAlgebra ℂ Y.left (Point.map i w).underlying := by
      apply Algebra.algebra_ext
      intro r
      have hp1 : Y.hom.appLE ⊤ ⊤ (by simp) = Y.hom.app ⊤ := Scheme.Hom.appLE_eq_app Y.hom
      simp only [RingHom.algebraMap_toAlgebra, RingHom.comp_apply,
        Scheme.baseRingToStalk_apply,
        Scheme.Modules.baseRingToGlobalSections_apply, hp1]
      rfl
    -- A κ(y)-basis of κ(y) ⊗[𝒪_y] Ω^1_{𝒪_y/ℂ} from the given algebraic basis.
    have hbR :
        (let A := Y.left.presheaf.stalk (Point.map i w).underlying
         let κ := Y.left.residueField (Point.map i w).underlying
         ∃ b : Module.Basis (Fin m) κ (κ ⊗[A] KaehlerDifferential ℂ A),
           ∀ j, b j = (1 : κ) ⊗ₜ[A] KaehlerDifferential.D ℂ A
             (Y.left.presheaf.germ U.1 (Point.map i w).underlying hyU' (F j))) := by
      obtain ⟨bY, hbY⟩ := hFbasis
      let A := Y.left.presheaf.stalk (Point.map i w).underlying
      let κ := Y.left.residueField (Point.map i w).underlying
      letI : Algebra Γ(Y.left, U.1) A :=
        Y.left.presheaf.algebra_section_stalk ⟨(Point.map i w).underlying, hyU'⟩
      letI : Module Γ(Y.left, U.1)
          ((Y.left.relativeDifferentials ℂ).presheaf.stalk
            (⟨(Point.map i w).underlying, hyU'⟩ : ↥U.1)) :=
        AlgebraicGeometry.Scheme.Modules.moduleSectionStalk _ ⟨(Point.map i w).underlying, hyU'⟩
      letI : IsScalarTower Γ(Y.left, U.1) A
          ((Y.left.relativeDifferentials ℂ).presheaf.stalk
            (⟨(Point.map i w).underlying, hyU'⟩ : ↥U.1)) :=
        AlgebraicGeometry.Scheme.Modules.isScalarTower_sectionStalk _ ⟨(Point.map i w).underlying, hyU'⟩
      have hUaff : IsAffineOpen U.1 := U.2
      refine ⟨((bY.baseChange A).map
          ((AlgebraicGeometry.Scheme.Modules.isBaseChange_germₗ
            (M := Y.left.relativeDifferentials ℂ)
            (⟨(Point.map i w).underlying, hyU'⟩ : ↥U.1) hUaff).equiv) |>.map
          (AlgebraicGeometry.Scheme.relativeDifferentialsStalkEquiv ℂ Y.left
            (Point.map i w).underlying)) |>.baseChange κ,
        fun j ↦ ?_⟩
      have h1 := IsBaseChange.equiv_tmul
        (AlgebraicGeometry.Scheme.Modules.isBaseChange_germₗ
          (M := Y.left.relativeDifferentials ℂ)
          (⟨(Point.map i w).underlying, hyU'⟩ : ↥U.1) hUaff) 1 (bY j)
      rw [Module.Basis.baseChange_apply, Module.Basis.map_apply, Module.Basis.map_apply,
        Module.Basis.baseChange_apply, h1, one_smul, hbY j]
      have h4 := AlgebraicGeometry.Scheme.Modules.germₗ_apply
        (M := Y.left.relativeDifferentials ℂ)
        (⟨(Point.map i w).underlying, hyU'⟩ : ↥U.1)
        ((Scheme.universalDerivation ℂ Y.left).d (F j))
      have h5 := AlgebraicGeometry.Scheme.relativeDifferentialsStalkEquiv_germ_d
        ℂ Y.left (Point.map i w).underlying U.1 hyU' (F j)
      exact (congrArg (fun t => (1 : κ) ⊗ₜ[↑A]
          (AlgebraicGeometry.Scheme.relativeDifferentialsStalkEquiv ℂ Y.left
            (Point.map i w).underlying t)) h4).trans
        (congrArg (fun t => (1 : κ) ⊗ₜ[↑A] t) h5)
    have hAdj_hb :
        (let A := Y.left.presheaf.stalk (Point.map i w).underlying
         let κ := Y.left.residueField (Point.map i w).underlying
         letI : Algebra ℂ Γ(Y.left, ⊤) := overSpecAlgebra Y ⊤
         letI : Algebra ℂ A :=
           ((Y.left.presheaf.germ ⊤ (Point.map i w).underlying trivial).hom.comp
             (algebraMap ℂ Γ(Y.left, ⊤))).toAlgebra
         letI : Algebra A κ := (Y.left.residue (Point.map i w).underlying).hom.toAlgebra
         ∃ b : Module.Basis (Fin m) κ (κ ⊗[A] KaehlerDifferential ℂ A),
           ∀ j, b j = (1 : κ) ⊗ₜ[A] KaehlerDifferential.D ℂ A
             (Y.left.presheaf.germ U.1 (Point.map i w).underlying hyU' (F j))) := by
      exact (congrArg
        (fun Q : Algebra ℂ (Y.left.presheaf.stalk (Point.map i w).underlying) =>
          ∃ b : Module.Basis (Fin m) (Y.left.residueField (Point.map i w).underlying)
            (Y.left.residueField (Point.map i w).underlying ⊗[
              Y.left.presheaf.stalk (Point.map i w).underlying]
              @KaehlerDifferential ℂ (Y.left.presheaf.stalk (Point.map i w).underlying) _ _ Q),
            ∀ j, b j = (1 : Y.left.residueField (Point.map i w).underlying) ⊗ₜ[
                Y.left.presheaf.stalk (Point.map i w).underlying]
              @KaehlerDifferential.D ℂ _ _ _ Q
                (Y.left.presheaf.germ U.1 (Point.map i w).underlying hyU' (F j)))
        hAlg).symm ▸ hbR
    obtain ⟨V, hmemV, hVsub, Wc, e', he', cChart, hcsrc, hctrg, hcV, hcW, hcmax, -, -⟩ :=
      ((jacobian_manifold_charts Y m).2.2.2.1) U.1 (Point.map i w) hyU' F hAdj_hb
    -- The index set of the adapted coordinates.
    let σ : Fin c ↪ Fin m :=
      ⟨fun j ↦ ⟨m - c + j.val, by have := j.isLt; omega⟩,
       fun j k h ↦ Fin.ext (by
         have hv := congrArg Fin.val h
         simp only [Fin.val_mk] at hv
         omega)⟩
    have hσge (j : Fin c) : m - c ≤ (σ j).val := Nat.le_add_right _ _
    refine ⟨cChart, σ, ?_, ⟨hcmax, ?_⟩⟩
    · rw [hcsrc]
      exact hmemV
    · intro x hxsrc
      have hxV : x ∈ (V : Set (ComplexPoint Y)) := hcsrc ▸ hxsrc
      have hxU' : x.underlying ∈ U.1 := hVsub hxV
      have hcxV : cChart x = e' ⟨x, hxV⟩ := hcV ⟨x, hxV⟩
      constructor
      · intro hmem
        intro k
        obtain ⟨w', rfl⟩ := hmem
        have hwV : (Point.map i w') ∈ (V : Set (ComplexPoint Y)) := hcsrc ▸ hxsrc
        have hcx : cChart (Point.map i w') = e' ⟨Point.map i w', hwV⟩ := hcV ⟨Point.map i w', hwV⟩
        have h0 : (ContinuousLinearEquiv.refl ℂ (Fin m → ℂ)) (cChart (Point.map i w')) (σ k) = 0 := by
          have hker : F (σ k) ∈ i.left.ker.ideal U := by
            rw [hFideal]
            exact Submodule.subset_span ⟨⟨σ k, hσge k⟩, rfl⟩
          have hker0 : (i.left.app U.1).hom (F (σ k)) = 0 :=
            RingHom.mem_ker.mp (Scheme.Hom.ker_apply i.left U ▸ hker)
          have hmap := Point.evaluate_map i U.1 (F (σ k)) w'
          rw [hker0] at hmap
          have hzero : Point.evaluate (i.left ⁻¹ᵁ U.1) (0 : Γ(W.left, i.left ⁻¹ᵁ U.1)) w' = 0 := by
            by_cases hw' : w'.underlying ∈ i.left ⁻¹ᵁ U.1
            · rw [Point.evaluate, dite_eq_left hw', map_zero, map_zero]
            · rw [Point.evaluate, dite_eq_right hw']
          show (cChart (Point.map i w')) (σ k) = 0
          rw [hcx, he' ⟨Point.map i w', hwV⟩]
          change Point.evaluate U.1 (F (σ k)) (Point.map i w') = 0
          rw [hmap, hzero]
        exact h0
      · intro hall
        rw [hTop.2.1]
        by_contra hx
        have hsupp : x.underlying ∉ i.left.ker.supportSet := by
          intro hmem
          have hclosed_range : IsClosed (Set.range i.left) :=
            i.left.isClosedEmbedding.isClosed_range
          change x.underlying ∈ (i.left.ker.support : Set _) at hmem
          rw [Scheme.Hom.support_ker, hclosed_range.closure_eq] at hmem
          exact hx hmem
        rw [Scheme.IdealSheafData.mem_supportSet_iff_of_mem hxU', Scheme.mem_zeroLocus_iff] at hsupp
        push_neg at hsupp
        obtain ⟨f, hf, hbasic⟩ := hsupp
        rw [hFideal, SetLike.mem_coe] at hf
        obtain ⟨g, hg⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hf
        have heval : Point.evaluate U.1 f x = 0 := by
          rw [← hg]
          show Point.evaluate U.1 (∑ t ∈ g.support, g t • F t.1) x = 0
          have heval_sum : ∀ s : Finset _,
              Point.evaluate U.1 (∑ t ∈ s, g t • F t.1) x =
                ∑ t ∈ s, Point.evaluate U.1 (g t • F t.1) x := by
            intro s
            induction s using Finset.induction with
            | empty => rw [Finset.sum_empty, Finset.sum_empty, heval0]
            | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, heval_add, ih]
          rw [heval_sum]
          apply Finset.sum_eq_zero
          intro t ht
          have hvanish : Point.evaluate U.1 (F t.1) x = 0 := by
            set k : Fin c := ⟨t.1.val - (m - c), by have := t.1.isLt; have := t.2; omega⟩ with hk
            have hσk : σ k = t.1 := Fin.ext (by
              rw [hk]
              show (⟨m - c + (t.1.val - (m - c)), _⟩ : Fin m).val = t.1.val
              simp only [Fin.val_mk]
              have := t.2
              omega)
            have h0 : (cChart x) (σ k) = 0 := hall k
            rw [hcxV, he' ⟨x, hxV⟩] at h0
            change Point.evaluate U.1 (F (σ k)) x = 0 at h0
            rw [hσk] at h0
            exact h0
          rw [smul_eq_mul, heval_mul, hvanish, mul_zero]
        have hne := (Point.mem_overOpen_basicOpen_iff_evaluate_ne_zero f x
          (show x ∈ Point.overOpen U.1 from hxU')).mp hbasic
        exact hne heval
  have hfr1 : Module.finrank ℝ (Fin m → ℂ) = 2 * m := by
    rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      Complex.finrank_real_complex, smul_eq_mul, mul_comm]
  have hfr2 : Module.finrank ℝ (Fin (m - c) → ℂ) = 2 * (m - c) := by
    rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      Complex.finrank_real_complex, smul_eq_mul, mul_comm]
  have hfr3 : Module.finrank ℝ (Fin m → ℂ) - Module.finrank ℝ (Fin (m - c) → ℂ) = 2 * c := by
    omega
  refine ⟨hT2Y, hSCY, hT2W, hSCW, inferInstance,
    ⟨inferInstance⟩, hAnalytic W (m - c), inferInstance, inferInstance, hAnalytic Y m,
    hTop.1, hS, ?_⟩
  let e : ComplexPoint W ≃ₜ Set.range (Point.map i : ComplexPoint W → ComplexPoint Y) :=
    (Homeomorph.Set.univ (ComplexPoint W)).symm.trans
      ((hTop.1.toIsEmbedding.homeomorphImage Set.univ).trans
        (Homeomorph.setCongr Set.image_univ))
  refine ⟨e, ?_, ?_, ?_, ?_, hfr1, hfr2, hfr3, ?_⟩
  · intro z
    rfl
  · have hfS : ∀ x, Point.map i x ∈ Set.range (Point.map i : ComplexPoint W → ComplexPoint Y) :=
      fun x => ⟨x, rfl⟩
    have hfd := hS.contMDiff_codRestrict hFM hfS
    have heq : (e : ComplexPoint W → _) = Set.codRestrict (Point.map i) _ hfS := by
      ext z
      rfl
    rw [heq]
    exact hfd
  · letI : ChartedSpace (Fin (m - c) → ℂ)
        (Set.range (Point.map i : ComplexPoint W → ComplexPoint Y)) := hS.chartedSpace
    letI : IsManifold 𝓘(ℂ, Fin (m - c) → ℂ) ⊤
        (Set.range (Point.map i : ComplexPoint W → ComplexPoint Y)) := hS.isManifold'
    refine (ContMDiff.iff_comp_isImmersion hSE.isImmersion).mpr ⟨e.symm.continuous, ?_⟩
    have h1 : ∀ z, (e z).1 = Point.map i z := fun z => rfl
    have h2 : Point.map i ∘ ⇑e.symm =
        (Subtype.val : Set.range (Point.map i : ComplexPoint W → ComplexPoint Y) →
          ComplexPoint Y) := by
      funext y
      have h3 := h1 (e.symm y)
      rw [e.apply_symm_apply] at h3
      exact h3.symm
    rw [h2]
    exact hS.contMDiff_val
  · intro φW φY hφW hφY z hz hφYsrc
    have hφWtz : φW z ∈ φW.target := φW.map_source hz
    have hφWsymm := contMDiffAt_symm_of_mem_maximalAtlas hφW hφWtz
    have hval := (hFM z).comp_of_eq hφWsymm (φW.left_inv hz)
    have hAt := (contMDiffAt_of_mem_maximalAtlas hφY hφYsrc).comp_of_eq hval
      (by simp [Function.comp_apply, φW.left_inv hz])
    exact (contMDiffAt_iff_contDiffAt.mp hAt).analyticAt
  · intro _
    have : IsProper (i.left ≫ Y.hom) := inferInstance
    have : IsProper W.hom := hWeq.symm ▸ inferInstanceAs (IsProper (i.left ≫ Y.hom))
    exact ⟨hCompY, hCompW⟩

end HodgeAtoms


module
public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicTopology.Cohomology.Cup.Basic
public import Other.AlgebraicGeometry.ComplexPoint.SmoothConnected
import HodgeAtoms.Nodes.ROOT.very_general_noether_lefschetz.hodge_lattice_criterion.hodge_riemann_positive.primitive_hodge_riemann.primitive_form_kahler_metric.real_class_agrees
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.hard_lefschetz_h2_to_top_minus_two.hard_lefschetz_all_degrees.ample_class_kahler_representative.projective_immersion
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.serre_core_chern_class
public import HodgeAtoms.Nodes.ROOT.very_general_noether_lefschetz.hodge_lattice_criterion.hodge_riemann_positive.primitive_hodge_riemann.primitive_form_kahler_metric.statement
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Combinatorics.Quiver.ReflQuiver
import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita
import Mathlib.Order.CompletePartialOrder
import Mathlib.RingTheory.Coalgebra.IsFrobenius
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.HopfAlgebra.Basic
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import Oka.AlgebraicGeometry.ProjectiveSpace.Basic
import HodgeAtoms.Nodes.«def».concept.stable_map_polarization.data_leaf1.data_leaf1
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.serre_core_chern_class.complex_chart_coordinate
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.center_maps.finite_pushforward_fibers.ample_pullback_closed_immersion
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.hard_lefschetz_h2_to_top_minus_two.hard_lefschetz_all_degrees.ample_class_kahler_representative
import HodgeAtoms.Nodes.ROOT.very_general_noether_lefschetz.hodge_lattice_criterion.hodge_riemann_positive.primitive_hodge_riemann.primitive_form_kahler_metric.coefficient_compatibility
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.hyperplane_cycle_class_public.hyperplaneCycleClass
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.restricted_serre_bundle_public.cubicHypersurfaceInclusion_isClosedImmersion
public import HodgeAtoms.Nodes.«def».cubic_fourfold
import TauCeti.LinearAlgebra.Dimension.Submodule
@[expose] public section
open CategoryTheory AlgebraicTopology.Singular AlgebraicGeometry
open scoped BigOperators Manifold ContDiff TauCeti.ComplexManifold

/- `ModuleCat ℤ` carries two `ℤ`-linear structures: the preadditive one (found by default) and the
module one `ModuleCat.Algebra.instLinear`, for which Mathlib provides `MonoidalLinear ℤ (ModuleCat ℤ)`.
Tau Ceti's cup at `k = ℤ` needs the latter (as do `HodgeAtoms.singularCohomologyGSemiring` and
`HodgeAtoms.singularCochainULiftIso` at `k = ℤ`). -/
attribute [local instance 2000] ModuleCat.Algebra.instLinear
attribute [local instance] MvPolynomial.gradedAlgebra

private theorem primitiveStandardProjectiveO1_isAmple :
    HodgeAtoms.IsAmple (standardProjectiveO1 5).1.left (standardProjectiveO1 5).2 := by
  let 𝒜 := MvPolynomial.homogeneousSubmodule (Fin 6) ℂ
  have hf : ∀ i : ULift (Fin 6), MvPolynomial.X i.down ∈ 𝒜 1 := fun i =>
    (MvPolynomial.mem_homogeneousSubmodule 1 _).mpr
      (MvPolynomial.isHomogeneous_X ℂ i.down)
  have hcover : (⨆ i : ULift (Fin 6),
      Proj.basicOpen 𝒜 (MvPolynomial.X i.down)) = ⊤ := by
    have hrange : Set.range (fun i : ULift (Fin 6) =>
        (MvPolynomial.X i.down : MvPolynomial (Fin 6) ℂ)) =
        Set.range (MvPolynomial.X : Fin 6 → MvPolynomial (Fin 6) ℂ) := by
      ext x
      simp only [Set.mem_range]
      constructor
      · rintro ⟨i, rfl⟩
        exact ⟨i.down, rfl⟩
      · rintro ⟨i, rfl⟩
        exact ⟨⟨i⟩, rfl⟩
    have hle : (HomogeneousIdeal.irrelevant 𝒜).toIdeal ≤
        Ideal.span (Set.range (fun i : ULift (Fin 6) =>
          MvPolynomial.X i.down)) := by
      rw [hrange]
      exact AlgebraicGeometry.Proj.irrelevant_le_span_range_X (Fin 6) ℂ
    exact Proj.iSup_basicOpen_eq_top _ _ hle
  haveI : CompactSpace (Proj 𝒜) :=
    QuasiCompact.compactSpace_of_compactSpace (Proj.toSpecZero 𝒜)
  change (TauCeti.AlgebraicGeometry.LineBundleClass.mk
    (⟨Proj.twistingSheaf 𝒜 (1 : ℤ), standardProjectiveO1_isInvertible 5⟩ :
      TauCeti.AlgebraicGeometry.InvertibleSheaf (Proj 𝒜))).IsAmple
  exact Proj.isAmple_twistingSheaf
    (fun i : ULift (Fin 6) => MvPolynomial.X i.down) hf hcover Nat.one_pos

private theorem primitiveHyperplanePullback_isAmple
    (Z : Scheme) (i : Z ⟶ (standardProjectiveO1 5).1.left)
    [IsClosedImmersion i] :
    HodgeAtoms.IsAmple Z
      ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback i).obj
        (standardProjectiveO1 5).2) :=
  HodgeAtoms.amplePullbackClosedImmersion i (standardProjectiveO1 5).2
    primitiveStandardProjectiveO1_isAmple

private theorem primitiveAmpleProjectiveImmersion
    (Y : Over (Spec (CommRingCat.of ℂ)))
    (hY : «def.projective_variety» Y.left Y.hom)
    [ConnectedSpace Y.left] [SmoothOfRelativeDimension 4 Y.hom]
    (A : TauCeti.AlgebraicGeometry.InvertibleSheaf Y.left)
    (hA : HodgeAtoms.IsAmple Y.left A) :
    ∃ (n : ℕ) (f : AlgebraicGeometry.ComplexPoint Y → TauCeti.ComplexProjectiveSpace n),
      MDifferentiable 𝓘(ℂ, Fin 4 → ℂ) 𝓘(ℂ, Fin n → ℂ) f ∧
      Manifold.IsImmersion 𝓘(ℂ, Fin 4 → ℂ) 𝓘(ℂ, Fin n → ℂ) ω f := by
  obtain ⟨n, f, _, _, _, _, _, _, hDiff, hImmersion⟩ :=
    HodgeAtoms.ampleClassProjectiveImmersion Y 4 (by omega) hY A hA
  exact ⟨n, f, hDiff, hImmersion⟩

private theorem primitiveCubicProjectiveImmersion
    (F : MvPolynomial (Fin 6) ℂ) (hF : F ≠ 0)
    (hhom : F ∈ MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 3)
    (hSmooth : («def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).2) :
    let Y := («def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).1
    letI : AlgebraicGeometry.SmoothOfRelativeDimension 4 Y.hom :=
      HodgeAtoms.cubicHypersurface_smoothOfRelativeDimension_four F hF hhom hSmooth
    ∃ (n : ℕ) (f : AlgebraicGeometry.ComplexPoint Y → TauCeti.ComplexProjectiveSpace n),
      MDifferentiable 𝓘(ℂ, Fin 4 → ℂ) 𝓘(ℂ, Fin n → ℂ) f ∧
      Manifold.IsImmersion 𝓘(ℂ, Fin 4 → ℂ) 𝓘(ℂ, Fin n → ℂ) ω f := by
  intro Y
  letI : IsProjective Y.hom :=
    HodgeAtoms.cubicHypersurface_isProjective F hF hhom hSmooth
  letI : AlgebraicGeometry.IsIntegral Y.left :=
    (HodgeAtoms.cubicHypersurface_isIntegral F hF hhom hSmooth).1
  letI : AlgebraicGeometry.Smooth Y.hom := hSmooth
  letI : AlgebraicGeometry.SmoothOfRelativeDimension 4 Y.hom :=
    HodgeAtoms.cubicHypersurface_smoothOfRelativeDimension_four F hF hhom hSmooth
  letI : QuasiSeparated Y.hom := inferInstance
  letI : QuasiSeparatedSpace Y.left := quasiSeparatedSpace_of_quasiSeparated Y.hom
  letI : ConnectedSpace Y.left := inferInstance
  letI : ConnectedSpace (AlgebraicGeometry.ComplexPoint Y) :=
    AlgebraicGeometry.ComplexPoint.connectedSpace Y
  letI : SecondCountableTopology (AlgebraicGeometry.ComplexPoint Y) :=
    ChartedSpace.secondCountable_of_sigmaCompact (Fin 4 → ℂ)
      (AlgebraicGeometry.ComplexPoint Y)
  letI : IsManifold 𝓘(ℂ, Fin 4 → ℂ) ω (AlgebraicGeometry.ComplexPoint Y) :=
    (HodgeAtoms.analytic_manifold_orientation_fundamental_class 4 Y).1.2.2.2.2
  let i : Y ⟶ (standardProjectiveO1 5).1 :=
    Over.homMk (HodgeAtoms.cubicHypersurfaceInclusion F hF hhom) (by
      let h := HodgeAtoms.cubicAmbientProjectiveSpaceComparison
      have hi := HodgeAtoms.cubicHypersurfaceStructureMapFactorization F hF hhom
        (Classical.choose h) (Classical.choose_spec h)
      rw [Classical.choose_spec h] at hi
      letI : GradedRing (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ) :=
        MvPolynomial.gradedAlgebra
      rw [show (standardProjectiveO1 5).1.hom =
        Proj.toSpecZero (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ) ≫
          Spec.map (CommRingCat.ofHom
            (algebraMap ℂ (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 0))) from by
        change Proj.toSpecCoeff (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ) = _
        rw [Proj.toSpecCoeff_def]]
      exact hi)
  let A : TauCeti.AlgebraicGeometry.InvertibleSheaf Y.left :=
    (TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback i.left).obj
      (standardProjectiveO1 5).2
  letI : AlgebraicGeometry.IsClosedImmersion i.left :=
    HodgeAtoms.cubicHypersurfaceInclusion_isClosedImmersion F hF hhom
  have hA : HodgeAtoms.IsAmple Y.left A := by
    exact primitiveHyperplanePullback_isAmple Y.left i.left
  have hY : «def.projective_variety» Y.left Y.hom :=
    ⟨inferInstance, inferInstance⟩
  exact primitiveAmpleProjectiveImmersion Y hY A hA

/-- The first Chern class of the holomorphic core chosen in the hyperplane cycle
construction is the algebraic first Chern class of the restricted Serre bundle. -/
@[blueprint "primitive_cubic_hyperplane_chern_class"]
theorem primitiveCubicHyperplaneChernClass
    (F : MvPolynomial (Fin 6) ℂ) (hF : F ≠ 0)
    (hhom : F ∈ MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 3)
    (hSmooth : («def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).2) :
    let _fourfold := «def.cubic_fourfold» F hF hhom hSmooth
    let Y := («def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).1
    letI : AlgebraicGeometry.Smooth Y.hom := hSmooth
    letI : AlgebraicGeometry.SmoothOfRelativeDimension 4 Y.hom :=
      HodgeAtoms.cubicHypersurface_smoothOfRelativeDimension_four F hF hhom hSmooth
    letI : IsProjective Y.hom :=
      HodgeAtoms.cubicHypersurface_isProjective F hF hhom hSmooth
    letI : AlgebraicGeometry.IsIntegral Y.left :=
      (HodgeAtoms.cubicHypersurface_isIntegral F hF hhom hSmooth).1
    letI : QuasiSeparated Y.hom := inferInstance
    letI : QuasiSeparatedSpace Y.left := quasiSeparatedSpace_of_quasiSeparated Y.hom
    letI : ConnectedSpace Y.left := inferInstance
    letI : ConnectedSpace (AlgebraicGeometry.ComplexPoint Y) :=
      AlgebraicGeometry.ComplexPoint.connectedSpace Y
    letI : SecondCountableTopology (AlgebraicGeometry.ComplexPoint Y) :=
      ChartedSpace.secondCountable_of_sigmaCompact (Fin 4 → ℂ)
        (AlgebraicGeometry.ComplexPoint Y)
    let bundleData := HodgeAtoms.hyperplaneCycleClass F hF hhom hSmooth
    let L := Classical.choose bundleData
    let hL := (Classical.choose_spec bundleData).1
    letI : L.IsContMDiff 𝓘(ℂ, Fin 4 → ℂ) ω := hL
    let h := HodgeAtoms.integralFirstChernClass 4
      (AlgebraicGeometry.ComplexPoint Y) L.Fiber
    let i : Y ⟶ (standardProjectiveO1 5).1 :=
      Over.homMk (HodgeAtoms.cubicHypersurfaceInclusion F hF hhom) (by
        let hc := HodgeAtoms.cubicAmbientProjectiveSpaceComparison
        have hi := HodgeAtoms.cubicHypersurfaceStructureMapFactorization F hF hhom
          (Classical.choose hc) (Classical.choose_spec hc)
        rw [Classical.choose_spec hc] at hi
        letI : GradedRing (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ) :=
          MvPolynomial.gradedAlgebra
        rw [show (standardProjectiveO1 5).1.hom =
          Proj.toSpecZero (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ) ≫
            Spec.map (CommRingCat.ofHom
              (algebraMap ℂ (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 0))) from by
          change Proj.toSpecCoeff (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ) = _
          rw [Proj.toSpecCoeff_def]]
        exact hi)
    let A : TauCeti.AlgebraicGeometry.InvertibleSheaf Y.left :=
      (TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback i.left).obj
        (standardProjectiveO1 5).2
    h = HodgeAtoms.algebraicLineBundleFirstChernClass Y 4 A := by
  intro _fourfold Y bundleData L hL h i A
  letI : IsProjective Y.hom :=
    HodgeAtoms.cubicHypersurface_isProjective F hF hhom hSmooth
  letI : AlgebraicGeometry.IsIntegral Y.left :=
    (HodgeAtoms.cubicHypersurface_isIntegral F hF hhom hSmooth).1
  letI : AlgebraicGeometry.SmoothOfRelativeDimension 4 Y.hom :=
    HodgeAtoms.cubicHypersurface_smoothOfRelativeDimension_four F hF hhom hSmooth
  letI : T2Space (AlgebraicGeometry.ComplexPoint Y) :=
    (HodgeAtoms.analytic_manifold_orientation_fundamental_class 4 Y).1.2.2.1
  letI : SecondCountableTopology (AlgebraicGeometry.ComplexPoint Y) :=
    ChartedSpace.secondCountable_of_sigmaCompact (Fin 4 → ℂ)
      (AlgebraicGeometry.ComplexPoint Y)
  letI : ConnectedSpace Y.left := inferInstance
  letI : IsClosedImmersion i.left :=
    HodgeAtoms.cubicHypersurfaceInclusion_isClosedImmersion F hF hhom
  change HodgeAtoms.integralFirstChernClass 4
      (AlgebraicGeometry.ComplexPoint Y) L.Fiber = _
  exact HodgeAtoms.serreCore_integralFirstChernClass F hF hhom hSmooth
    i rfl L hL
    (Classical.choose_spec bundleData).2.1
    (by
      simpa [L, HodgeAtoms.complexChartCoordinate_eq_mk] using
        (Classical.choose_spec bundleData).2.2.1)

/-- On a smooth cubic fourfold there is a Kähler metric whose fundamental two-form represents a nonzero integer multiple of the complexified real hyperplane class. -/
@[blueprint "primitive_form_kahler_metric"]
theorem primitiveHodgeRiemann_primitive_form_kahler_metric
    (F : MvPolynomial (Fin 6) ℂ) (hF : F ≠ 0)
    (hhom : F ∈ MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 3)
    (hSmooth : («def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).2) :
    primitiveFormKahlerMetricStatement F hF hhom hSmooth := by
  unfold primitiveFormKahlerMetricStatement
  intro Y X i A h
  letI : IsProjective Y.hom :=
    HodgeAtoms.cubicHypersurface_isProjective F hF hhom hSmooth
  letI : AlgebraicGeometry.IsIntegral Y.left :=
    (HodgeAtoms.cubicHypersurface_isIntegral F hF hhom hSmooth).1
  letI : AlgebraicGeometry.SmoothOfRelativeDimension 4 Y.hom :=
    HodgeAtoms.cubicHypersurface_smoothOfRelativeDimension_four F hF hhom hSmooth
  letI : T2Space (AlgebraicGeometry.ComplexPoint Y) :=
    (HodgeAtoms.analytic_manifold_orientation_fundamental_class 4 Y).1.2.2.1
  letI : SecondCountableTopology (AlgebraicGeometry.ComplexPoint Y) :=
    ChartedSpace.secondCountable_of_sigmaCompact (Fin 4 → ℂ) (AlgebraicGeometry.ComplexPoint Y)
  letI : ConnectedSpace Y.left := inferInstance
  letI : AlgebraicGeometry.IsClosedImmersion i.left :=
    HodgeAtoms.cubicHypersurfaceInclusion_isClosedImmersion F hF hhom
  have hA : HodgeAtoms.IsAmple Y.left A := by
    exact primitiveHyperplanePullback_isAmple Y.left i.left
  have hN : 2 ≤ 4 := by norm_num
  have hY : «def.projective_variety» Y.left Y.hom :=
    ⟨inferInstance, inferInstance⟩
  have hK := HodgeAtoms.ample_class_kahler_representative Y 4 hN hY A hA
  obtain ⟨m, σ, hσ, hm, η, hη, hcl⟩ := hK
  refine ⟨m, σ, hσ, hm, η, hη, ?_⟩
  letI : IsManifold 𝓘(ℝ, Fin 4 → ℂ) ∞ (AlgebraicGeometry.ComplexPoint Y) :=
    (HodgeAtoms.underlyingRealTangent (Module.finrank ℂ (Fin 4 → ℂ)) rfl
      (AlgebraicGeometry.ComplexPoint Y)).2.1
  have hCoeff := primitiveFormCoefficientCompatibility
    (TopCat.of (AlgebraicGeometry.ComplexPoint Y)) 2 h
  have hBridge := primitiveFormRealClassAgrees X 2 h
  refine hcl.trans ?_
  rw [← Int.cast_smul_eq_zsmul ℂ m]
  rw [hBridge]
  exact congrArg ((m : ℂ) • ·) hCoeff

end

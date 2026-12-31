module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.sheaf_singular_comparison.integral_first_chern_class
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.integral_coefficient_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.algebraic_line_bundle_core_is_holomorphic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.rational_equivalence_and_proper_pushforward.section_divisor_class_independent.fiber_divisor_resolved_class.analytic_pullback_bundle_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.rational_equivalence_and_proper_pushforward.section_divisor_class_independent.fiber_divisor_resolved_class.analytic_chern_helpers
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.rational_equivalence_and_proper_pushforward.section_divisor_class_independent.fiber_divisor_resolved_class.analytic_pullback_composition_class
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.rational_equivalence_and_proper_pushforward.section_divisor_class_independent.fiber_divisor_resolved_class.analytic_chern_flat_restriction_y
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.rational_equivalence_and_proper_pushforward.section_divisor_class_independent.fiber_divisor_resolved_class.analytic_chern_flat_restriction_x
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.rational_equivalence_and_proper_pushforward.section_divisor_class_independent.fiber_divisor_resolved_class.analytic_chern_functoriality_global
public import TauCeti.AlgebraicTopology.Cohomology.Point
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.Open
public import TauCeti.AlgebraicGeometry.LineBundle.Pullback
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.Geometry.Manifold.Diffeomorph
public import HodgeAtoms.Nodes.def.ROOT.nonempty.noether_lefschetz_general.hyperplane_class.hyperplane_cycle_class.cochain_model_comparison
import HodgeAtoms.Nodes.«def».general_analytic_line_bundle_of_invertible_sheaf.smooth_finite_type_clopen_constant_relative_dimension
import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.RelativeDimension

/-!
# Global Chern classes by clopen gluing
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace
attribute [local instance 2000] ModuleCat.Algebra.instLinear
open TopologicalSpace.Opens
open scoped Manifold ContDiff

namespace HodgeAtoms

/-- Step of the analytic pullback Chern class theorem: the integral first Chern classes glue
over clopen pieces of constant relative dimension to global integral singular classes, with
the stated restrictions, global identifications, and functoriality under f. -/
@[blueprint "analytic_chern_global_gluing"]
theorem analytic_chern_global_gluing
    (X Y : Over (Spec ↧ℂ))
    [Smooth X.hom] [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [IsSeparated X.hom]
    [Smooth Y.hom] [LocallyOfFiniteType Y.hom] [QuasiCompact Y.hom] [IsSeparated Y.hom]
    [T2Space (ComplexPoint X)] [T2Space (ComplexPoint Y)]
    (f : X ⟶ Y)
    (L : TauCeti.AlgebraicGeometry.InvertibleSheaf Y.left) :
    let fL : TauCeti.AlgebraicGeometry.InvertibleSheaf X.left :=
      (TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback f.left).obj L
    let LY := generalAnalyticLineBundle Y L
    let LX := generalAnalyticLineBundle X fL
    let f_top : TopCat.of (ComplexPoint X) ⟶ TopCat.of (ComplexPoint Y) :=
      TopCat.ofHom (Point.continuousMap f)
    letI : SecondCountableTopology (ComplexPoint X) :=
      generalAnalyticLineBundle_finite_type_second_countable X
    letI : SecondCountableTopology (ComplexPoint Y) :=
      generalAnalyticLineBundle_finite_type_second_countable Y
    ∃ (cX : AlgebraicTopology.Singular.Cohomology ℤ (TopCat.of (ComplexPoint X)) 2)
        (cY : AlgebraicTopology.Singular.Cohomology ℤ (TopCat.of (ComplexPoint Y)) 2),
      (∀ (U : X.left.Opens) (_ : IsClopen (U : Set X.left)) (e : ℕ)
          [SmoothOfRelativeDimension e (U.ι ≫ X.hom)],
        let XU := ComplexPoint.openScheme X U
        let incU : XU ⟶ X := ComplexPoint.openInclusion X U
        let fU : XU ⟶ Y := incU ≫ f
        let ιU : TopCat.of (ComplexPoint XU) ⟶ TopCat.of (ComplexPoint X) :=
          TopCat.ofHom (Point.continuousMap incU)
        let fLU := (TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback incU.left).obj fL
        let LXU := generalAnalyticLineBundle XU fLU
        letI : SmoothOfRelativeDimension e XU.hom :=
          inferInstanceAs (SmoothOfRelativeDimension e (U.ι ≫ X.hom))
        letI : T2Space (ComplexPoint XU) :=
          (ComplexPoint.isOpenEmbedding_map_open X U).t2Space
        letI : SecondCountableTopology (ComplexPoint XU) :=
          (ComplexPoint.isOpenEmbedding_map_open X U).isEmbedding.secondCountableTopology
        letI : LXU.IsContMDiff 𝓘(ℂ, Fin e → ℂ) ω :=
          (algebraicLineBundleCore_isHolomorphic XU fLU).1 e
        letI : ContMDiffVectorBundle ω ℂ
            ((Point.continuousMap fU : ComplexPoint XU → ComplexPoint Y) *ᵖ LY.Fiber)
            𝓘(ℂ, Fin e → ℂ) :=
          (algebraicLineBundleCore_isHolomorphic Y L).2 XU fU e
        AlgebraicTopology.Singular.cohomologyMap ℤ 2 ιU cX =
          integralFirstChernClass e (ComplexPoint XU) LXU.Fiber ∧
        AlgebraicTopology.Singular.cohomologyMap ℤ 2 ιU cX =
          integralFirstChernClass e (ComplexPoint XU)
            ((Point.continuousMap fU : ComplexPoint XU → ComplexPoint Y) *ᵖ LY.Fiber)) ∧
      (∀ (V : Y.left.Opens) (_ : IsClopen (V : Set Y.left)) (d : ℕ)
          [SmoothOfRelativeDimension d (V.ι ≫ Y.hom)],
        let YV := ComplexPoint.openScheme Y V
        let incV : YV ⟶ Y := ComplexPoint.openInclusion Y V
        let ιV : TopCat.of (ComplexPoint YV) ⟶ TopCat.of (ComplexPoint Y) :=
          TopCat.ofHom (Point.continuousMap incV)
        let LV := (TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback incV.left).obj L
        let LYV := generalAnalyticLineBundle YV LV
        letI : SmoothOfRelativeDimension d YV.hom :=
          inferInstanceAs (SmoothOfRelativeDimension d (V.ι ≫ Y.hom))
        letI : T2Space (ComplexPoint YV) :=
          (ComplexPoint.isOpenEmbedding_map_open Y V).t2Space
        letI : SecondCountableTopology (ComplexPoint YV) :=
          (ComplexPoint.isOpenEmbedding_map_open Y V).isEmbedding.secondCountableTopology
        letI : LYV.IsContMDiff 𝓘(ℂ, Fin d → ℂ) ω :=
          (algebraicLineBundleCore_isHolomorphic YV LV).1 d
        AlgebraicTopology.Singular.cohomologyMap ℤ 2 ιV cY =
          integralFirstChernClass d (ComplexPoint YV) LYV.Fiber) ∧
      (∀ (e : ℕ) [SmoothOfRelativeDimension e X.hom],
        letI : LX.IsContMDiff 𝓘(ℂ, Fin e → ℂ) ω :=
          (algebraicLineBundleCore_isHolomorphic X fL).1 e
        letI : ContMDiffVectorBundle ω ℂ
            ((Point.continuousMap f : ComplexPoint X → ComplexPoint Y) *ᵖ LY.Fiber)
            𝓘(ℂ, Fin e → ℂ) :=
          (algebraicLineBundleCore_isHolomorphic Y L).2 X f e
        cX = integralFirstChernClass e (ComplexPoint X) LX.Fiber ∧
        cX = integralFirstChernClass e (ComplexPoint X)
          ((Point.continuousMap f : ComplexPoint X → ComplexPoint Y) *ᵖ LY.Fiber)) ∧
      (∀ (d : ℕ) [SmoothOfRelativeDimension d Y.hom],
        letI : LY.IsContMDiff 𝓘(ℂ, Fin d → ℂ) ω :=
          (algebraicLineBundleCore_isHolomorphic Y L).1 d
        cY = integralFirstChernClass d (ComplexPoint Y) LY.Fiber) ∧
      cX = AlgebraicTopology.Singular.cohomologyMap ℤ 2 f_top cY ∧
      (integralCoefficientMap (TopCat.of (ComplexPoint X)) 2).hom
          ((cochainModelComparison ℤ (TopCat.of (ComplexPoint X)) 2).hom cX) =
        ((forget₂ (ModuleCat ℚ) AddCommGrpCat).map
          (TopCat.singularCohomologyMap (R := ModuleCat.of ℚ ℚ) (k := ℚ)
            (M := ModuleCat.of ℚ ℚ) f_top 2)).hom
          ((integralCoefficientMap (TopCat.of (ComplexPoint Y)) 2).hom
            ((cochainModelComparison ℤ (TopCat.of (ComplexPoint Y)) 2).hom cY)) := by
  haveI : SecondCountableTopology (ComplexPoint X) :=
    generalAnalyticLineBundle_finite_type_second_countable X
  haveI : SecondCountableTopology (ComplexPoint Y) :=
    generalAnalyticLineBundle_finite_type_second_countable Y
  obtain ⟨n, U, d, hUcl, hUpair, hUcover, hUdim⟩ :=
    generalAnalyticLineBundle_smoothFiniteTypeClopenConstantRelativeDimension X.left X.hom
  obtain ⟨m, V, de, hVcl, hVpair, hVcover, hVdim⟩ :=
    generalAnalyticLineBundle_smoothFiniteTypeClopenConstantRelativeDimension Y.left Y.hom
  have hBijX : Function.Bijective
      (fun c : AlgebraicTopology.Singular.Cohomology ℤ (TopCat.of (ComplexPoint X)) 2 =>
        fun i : Fin n =>
          AlgebraicTopology.Singular.cohomologyMap ℤ 2
            (TopCat.ofHom (Point.continuousMap (ComplexPoint.openInclusion X (U i)))) c) :=
    singularCohomology_clopen_partition_bijective X n U hUcl hUpair hUcover
  have hBijY : Function.Bijective
      (fun c : AlgebraicTopology.Singular.Cohomology ℤ (TopCat.of (ComplexPoint Y)) 2 =>
        fun i : Fin m =>
          AlgebraicTopology.Singular.cohomologyMap ℤ 2
            (TopCat.ofHom (Point.continuousMap (ComplexPoint.openInclusion Y (V i)))) c) :=
    singularCohomology_clopen_partition_bijective Y m V hVcl hVpair hVcover
  obtain ⟨cX, hcX⟩ := hBijX.2 fun i => by
    haveI : SmoothOfRelativeDimension (d i) ((U i).ι ≫ X.hom) := hUdim i
    haveI : SmoothOfRelativeDimension (d i) (ComplexPoint.openScheme X (U i)).hom :=
      inferInstanceAs (SmoothOfRelativeDimension (d i) ((U i).ι ≫ X.hom))
    haveI : T2Space (ComplexPoint (ComplexPoint.openScheme X (U i))) :=
      (ComplexPoint.isOpenEmbedding_map_open X (U i)).t2Space
    haveI : SecondCountableTopology (ComplexPoint (ComplexPoint.openScheme X (U i))) :=
      (ComplexPoint.isOpenEmbedding_map_open X (U i)).isEmbedding.secondCountableTopology
    haveI : (generalAnalyticLineBundle (ComplexPoint.openScheme X (U i))
        ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback
          (ComplexPoint.openInclusion X (U i)).left).obj
          ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback f.left).obj
            L))).IsContMDiff 𝓘(ℂ, Fin (d i) → ℂ) ω :=
      (algebraicLineBundleCore_isHolomorphic _ _).1 (d i)
    exact integralFirstChernClass (d i) (ComplexPoint (ComplexPoint.openScheme X (U i)))
      (generalAnalyticLineBundle (ComplexPoint.openScheme X (U i))
        ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback
          (ComplexPoint.openInclusion X (U i)).left).obj
          ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback f.left).obj
            L))).Fiber
  obtain ⟨cY, hcY⟩ := hBijY.2 fun j => by
    haveI : SmoothOfRelativeDimension (de j) ((V j).ι ≫ Y.hom) := hVdim j
    haveI : SmoothOfRelativeDimension (de j) (ComplexPoint.openScheme Y (V j)).hom :=
      inferInstanceAs (SmoothOfRelativeDimension (de j) ((V j).ι ≫ Y.hom))
    haveI : T2Space (ComplexPoint (ComplexPoint.openScheme Y (V j))) :=
      (ComplexPoint.isOpenEmbedding_map_open Y (V j)).t2Space
    haveI : SecondCountableTopology (ComplexPoint (ComplexPoint.openScheme Y (V j))) :=
      (ComplexPoint.isOpenEmbedding_map_open Y (V j)).isEmbedding.secondCountableTopology
    haveI : (generalAnalyticLineBundle (ComplexPoint.openScheme Y (V j))
        ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback
          (ComplexPoint.openInclusion Y (V j)).left).obj L)).IsContMDiff
          𝓘(ℂ, Fin (de j) → ℂ) ω :=
      (algebraicLineBundleCore_isHolomorphic _ _).1 (de j)
    exact integralFirstChernClass (de j) (ComplexPoint (ComplexPoint.openScheme Y (V j)))
      (generalAnalyticLineBundle (ComplexPoint.openScheme Y (V j))
        ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback
          (ComplexPoint.openInclusion Y (V j)).left).obj L)).Fiber
  have hR : ∀ {A B : Over (Spec ↧ℂ)} (g : A ⟶ B)
      (M : TauCeti.AlgebraicGeometry.InvertibleSheaf B.left) (r : ℕ)
      [SmoothOfRelativeDimension r A.hom] [SmoothOfRelativeDimension r B.hom]
      [T2Space (ComplexPoint A)] [T2Space (ComplexPoint B)]
      [SecondCountableTopology (ComplexPoint A)]
      [SecondCountableTopology (ComplexPoint B)]
      [(generalAnalyticLineBundle B M).IsContMDiff 𝓘(ℂ, Fin r → ℂ) ω]
      [(generalAnalyticLineBundle A
        ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback g.left).obj M)).IsContMDiff
          𝓘(ℂ, Fin r → ℂ) ω],
      AlgebraicTopology.Singular.cohomologyMap ℤ 2 (TopCat.ofHom (Point.continuousMap g))
        (integralFirstChernClass r (ComplexPoint B) (generalAnalyticLineBundle B M).Fiber) =
      integralFirstChernClass r (ComplexPoint A)
        (generalAnalyticLineBundle A ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback
          g.left).obj M)).Fiber := by
    intro A B g M r _ _ _ _ _ _ _ _
    have hPull : ContMDiffVectorBundle ω ℂ
        ((Point.continuousMap g : ComplexPoint A → ComplexPoint B) *ᵖ
          (generalAnalyticLineBundle B M).Fiber) 𝓘(ℂ, Fin r → ℂ) :=
      (algebraicLineBundleCore_isHolomorphic B M).2 A g r
    obtain ⟨e_fib, Φ, _hΦ, hΦsymm, _, hΦhol⟩ := analytic_pullback_bundle_iso A B g M
    have h1 : integralFirstChernClass r (ComplexPoint A)
          (generalAnalyticLineBundle A
            ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback g.left).obj M)).Fiber =
        integralFirstChernClass r (ComplexPoint A)
          ((Point.continuousMap g : ComplexPoint A → ComplexPoint B) *ᵖ
            (generalAnalyticLineBundle B M).Fiber) := by
      refine integralFirstChernClass_of_bundleEquiv r (ComplexPoint A) _ _ e_fib ?_
      have hinv := (hΦhol r).2
      refine hinv.congr ?_
      intro q
      exact (hΦsymm q).symm
    let gHol : ContMDiffMap 𝓘(ℂ, Fin r → ℂ) 𝓘(ℂ, Fin r → ℂ)
        (ComplexPoint A) (ComplexPoint B) ω :=
      ⟨Point.map g, complexPoint_map_contMDiff A B g r r⟩
    have h2 : integralFirstChernClass r (ComplexPoint A)
          ((Point.continuousMap g : ComplexPoint A → ComplexPoint B) *ᵖ
            (generalAnalyticLineBundle B M).Fiber) =
        AlgebraicTopology.Singular.cohomologyMap ℤ 2 (TopCat.ofHom (Point.continuousMap g))
          (integralFirstChernClass r (ComplexPoint B) (generalAnalyticLineBundle B M).Fiber) :=
      integralFirstChernClass_pullback r r (ComplexPoint A) (ComplexPoint B) gHol
        (generalAnalyticLineBundle B M).Fiber
    exact (h1.trans h2).symm
  have hChernDim : ∀ {A : Over (Spec ↧ℂ)}
      (N : TauCeti.AlgebraicGeometry.InvertibleSheaf A.left) {p q : ℕ}
      [SmoothOfRelativeDimension p A.hom] [SmoothOfRelativeDimension q A.hom]
      [T2Space (ComplexPoint A)] [SecondCountableTopology (ComplexPoint A)]
      [(generalAnalyticLineBundle A N).IsContMDiff 𝓘(ℂ, Fin p → ℂ) ω]
      [(generalAnalyticLineBundle A N).IsContMDiff 𝓘(ℂ, Fin q → ℂ) ω],
      integralFirstChernClass p (ComplexPoint A) (generalAnalyticLineBundle A N).Fiber =
        integralFirstChernClass q (ComplexPoint A) (generalAnalyticLineBundle A N).Fiber := by
    classical
    intro A N p q _ _ _ _ _ _
    by_cases hne : Nonempty (ComplexPoint A)
    · obtain ⟨z⟩ := hne
      haveI : Nonempty ↥A.left := ⟨z.underlying⟩
      have hp : topologicalKrullDim ↥A.left = p :=
        TauCeti.AlgebraicGeometry.topologicalKrullDim_eq_of_smoothOfRelativeDimension A.hom
      have hq : topologicalKrullDim ↥A.left = q :=
        TauCeti.AlgebraicGeometry.topologicalKrullDim_eq_of_smoothOfRelativeDimension A.hom
      have hpq : p = q := by exact_mod_cast hp.symm.trans hq
      subst hpq
      rfl
    · haveI : IsEmpty (ComplexPoint A) := not_nonempty_iff.mp hne
      have hdim : (TopCat.toSSet.obj (TopCat.of (ComplexPoint A))).HasDimensionLT 0 :=
        (SSet.notNonempty_iff_hasDimensionLT_zero _).mp fun ⟨σ⟩ ↦
          isEmptyElim (TopCat.toSSetObj₀Equiv σ)
      have hchain : CategoryTheory.Limits.IsZero
          (AlgebraicTopology.Singular.SingularChainComplex ℤ (TopCat.of (ComplexPoint A))) :=
        (TopCat.toSSet.obj (TopCat.of (ComplexPoint A))).isZero_chainComplex _
      have hco : CategoryTheory.Limits.IsZero
          (AlgebraicTopology.Singular.SingularCochainComplex ℤ (TopCat.of (ComplexPoint A))) := by
        have hterm : ∀ (k : ℕ), CategoryTheory.Limits.IsZero
            ((AlgebraicTopology.Singular.SingularCochainComplex ℤ (TopCat.of (ComplexPoint A))).X k) := by
          intro k
          have hKn : CategoryTheory.Limits.IsZero
              ((AlgebraicTopology.Singular.SingularChainComplex ℤ (TopCat.of (ComplexPoint A))).X k) :=
            (HomologicalComplex.eval _ _ k).map_isZero hchain
          have hKnSub : Subsingleton
              ((AlgebraicTopology.Singular.SingularChainComplex ℤ (TopCat.of (ComplexPoint A))).X k) :=
            ModuleCat.isZero_iff_subsingleton.mp hKn
          show CategoryTheory.Limits.IsZero (ModuleCat.of ℤ
            (Module.Dual ℤ ((AlgebraicTopology.Singular.SingularChainComplex ℤ (TopCat.of (ComplexPoint A))).X k)))
          apply ModuleCat.isZero_of_iff_subsingleton.mpr
          exact ⟨fun φ ψ => LinearMap.ext fun x => by rw [hKnSub.elim x 0, map_zero, map_zero]⟩
        refine ⟨fun Y => ⟨⟨⟨0⟩, fun f => ?_⟩⟩, fun Y => ⟨⟨⟨0⟩, fun f => ?_⟩⟩⟩
        · apply HomologicalComplex.hom_ext f
          intro i
          exact (hterm i).eq_of_src _ _
        · apply HomologicalComplex.hom_ext f
          intro i
          exact (hterm i).eq_of_tgt _ _
      have hh : CategoryTheory.Limits.IsZero
          (AlgebraicTopology.Singular.Cohomology ℤ (TopCat.of (ComplexPoint A)) 2) :=
        (HomologicalComplex.homologyFunctor (ModuleCat.{0} ℤ) (ComplexShape.up ℕ) 2).map_isZero hco
      haveI : Subsingleton (AlgebraicTopology.Singular.Cohomology ℤ
          (TopCat.of (ComplexPoint A)) 2) :=
        ModuleCat.isZero_iff_subsingleton.mp hh
      exact Subsingleton.elim _ _
  refine ⟨cX, cY, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro U' hclopen e' _
    haveI : SmoothOfRelativeDimension e' (ComplexPoint.openScheme X U').hom :=
      inferInstanceAs (SmoothOfRelativeDimension e' (U'.ι ≫ X.hom))
    haveI : T2Space (ComplexPoint (ComplexPoint.openScheme X U')) :=
      (ComplexPoint.isOpenEmbedding_map_open X U').t2Space
    haveI : SecondCountableTopology (ComplexPoint (ComplexPoint.openScheme X U')) :=
      (ComplexPoint.isOpenEmbedding_map_open X U').isEmbedding.secondCountableTopology
    haveI : (generalAnalyticLineBundle (ComplexPoint.openScheme X U')
        ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback
          (ComplexPoint.openInclusion X U').left).obj
          ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback
            f.left).obj L))).IsContMDiff
            𝓘(ℂ, Fin e' → ℂ) ω :=
      (algebraicLineBundleCore_isHolomorphic _ _).1 e'
    haveI : (generalAnalyticLineBundle (ComplexPoint.openScheme X U')
        ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback
          (ComplexPoint.openInclusion X U' ≫ f).left).obj
          L)).IsContMDiff
            𝓘(ℂ, Fin e' → ℂ) ω :=
      (algebraicLineBundleCore_isHolomorphic _ _).1 e'
    have hA : AlgebraicTopology.Singular.cohomologyMap ℤ 2
        (TopCat.ofHom (Point.continuousMap (ComplexPoint.openInclusion X U'))) cX =
        integralFirstChernClass e' (ComplexPoint (ComplexPoint.openScheme X U'))
          ((generalAnalyticLineBundle (ComplexPoint.openScheme X U')
            ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback
              (ComplexPoint.openInclusion X U').left).obj
              ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback
                f.left).obj L))).Fiber) :=
      analyticChernFlatRestrictionX X
        ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback f.left).obj L) n U d hUcl hUpair
        hUcover hUdim cX (fun j => congrFun hcX j) U' hclopen e'
    have hMid : integralFirstChernClass e' (ComplexPoint (ComplexPoint.openScheme X U'))
          ((generalAnalyticLineBundle (ComplexPoint.openScheme X U')
            ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback
              (ComplexPoint.openInclusion X U' ≫ f).left).obj L))).Fiber =
        integralFirstChernClass e' (ComplexPoint (ComplexPoint.openScheme X U'))
          ((generalAnalyticLineBundle (ComplexPoint.openScheme X U')
            ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback
              (ComplexPoint.openInclusion X U').left).obj
              ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback
                f.left).obj L)))).Fiber :=
      analyticPullbackCompositionChern (A := ComplexPoint.openScheme X U') (B := X) (C := Y)
        (ga := ComplexPoint.openInclusion X U') (gb := f) (r := e') (L := L)
    haveI : ContMDiffVectorBundle ω ℂ
          ((Point.continuousMap (ComplexPoint.openInclusion X U' ≫ f) :
            ComplexPoint (ComplexPoint.openScheme X U') → ComplexPoint Y) *ᵖ
            (generalAnalyticLineBundle Y L).Fiber) 𝓘(ℂ, Fin e' → ℂ) :=
      (algebraicLineBundleCore_isHolomorphic Y L).2 (ComplexPoint.openScheme X U')
        (ComplexPoint.openInclusion X U' ≫ f) e'
    have hB : integralFirstChernClass e' (ComplexPoint (ComplexPoint.openScheme X U'))
          ((generalAnalyticLineBundle (ComplexPoint.openScheme X U')
            ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback
              (ComplexPoint.openInclusion X U').left).obj
              ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback
                f.left).obj L)))).Fiber =
        integralFirstChernClass e' (ComplexPoint (ComplexPoint.openScheme X U'))
          ((Point.continuousMap (ComplexPoint.openInclusion X U' ≫ f) :
              ComplexPoint (ComplexPoint.openScheme X U') → ComplexPoint Y) *ᵖ
            (generalAnalyticLineBundle Y L).Fiber) := by
      rw [← hMid]
      have hPull : ContMDiffVectorBundle ω ℂ
          ((Point.continuousMap (ComplexPoint.openInclusion X U' ≫ f) :
            ComplexPoint (ComplexPoint.openScheme X U') → ComplexPoint Y) *ᵖ
            (generalAnalyticLineBundle Y L).Fiber) 𝓘(ℂ, Fin e' → ℂ) := by
        exact (algebraicLineBundleCore_isHolomorphic Y L).2 (ComplexPoint.openScheme X U')
          (ComplexPoint.openInclusion X U' ≫ f) e'
      obtain ⟨e_fib, Φ, _hΦ, hΦsymm, _, hΦhol⟩ := analytic_pullback_bundle_iso
        (ComplexPoint.openScheme X U') Y (ComplexPoint.openInclusion X U' ≫ f) L
      refine integralFirstChernClass_of_bundleEquiv e' (ComplexPoint (ComplexPoint.openScheme X U')) _ _ e_fib ?_
      have hinv := (hΦhol e').2
      refine hinv.congr ?_
      intro q
      exact (hΦsymm q).symm
    exact ⟨hA, hA.trans hB⟩
  · intro V' hclopen d' _
    exact analyticChernFlatRestrictionY Y L m V de hVcl hVpair hVcover hVdim cY
      (fun j => congrFun hcY j) V' hclopen d'
  · intro e' _
    haveI : (generalAnalyticLineBundle X
        ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback f.left).obj L)).IsContMDiff
          𝓘(ℂ, Fin e' → ℂ) ω :=
        (algebraicLineBundleCore_isHolomorphic X _).1 e'
    have hPull : ContMDiffVectorBundle ω ℂ
        ((Point.continuousMap f : ComplexPoint X → ComplexPoint Y) *ᵖ
          (generalAnalyticLineBundle Y L).Fiber) 𝓘(ℂ, Fin e' → ℂ) :=
      (algebraicLineBundleCore_isHolomorphic Y L).2 X f e'
    have hIso : integralFirstChernClass e' (ComplexPoint X)
          ((generalAnalyticLineBundle X
            ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback f.left).obj L)).Fiber) =
        integralFirstChernClass e' (ComplexPoint X)
          ((Point.continuousMap f : ComplexPoint X → ComplexPoint Y) *ᵖ
            (generalAnalyticLineBundle Y L).Fiber) := by
      obtain ⟨e_fib, Φ, _hΦ, hΦsymm, _, hΦhol⟩ := analytic_pullback_bundle_iso X Y f L
      refine integralFirstChernClass_of_bundleEquiv e' (ComplexPoint X) _ _ e_fib ?_
      have hinv := (hΦhol e').2
      refine hinv.congr ?_
      intro q
      exact (hΦsymm q).symm
    have hA : cX = integralFirstChernClass e' (ComplexPoint X)
          ((generalAnalyticLineBundle X
            ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback f.left).obj L)).Fiber) := by
        apply hBijX.1
        funext i
        haveI : SmoothOfRelativeDimension (d i) ((U i).ι ≫ X.hom) := hUdim i
        haveI : SmoothOfRelativeDimension (d i) (ComplexPoint.openScheme X (U i)).hom :=
          inferInstanceAs (SmoothOfRelativeDimension (d i) ((U i).ι ≫ X.hom))
        haveI : T2Space (ComplexPoint (ComplexPoint.openScheme X (U i))) :=
          (ComplexPoint.isOpenEmbedding_map_open X (U i)).t2Space
        haveI : SecondCountableTopology
            (ComplexPoint (ComplexPoint.openScheme X (U i))) :=
          (ComplexPoint.isOpenEmbedding_map_open X (U i)).isEmbedding.secondCountableTopology
        haveI : SmoothOfRelativeDimension e' (ComplexPoint.openScheme X (U i)).hom := by
          rw [show (ComplexPoint.openScheme X (U i)).hom = ((U i).ι ≫ X.hom) from rfl]
          rw [← Nat.zero_add e']
          exact smoothOfRelativeDimension_comp (n := 0) (m := e') (f := (U i).ι) (g := X.hom)
        haveI : (generalAnalyticLineBundle (ComplexPoint.openScheme X (U i))
            ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback
              (ComplexPoint.openInclusion X (U i)).left).obj
              ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback f.left).obj
                L))).IsContMDiff 𝓘(ℂ, Fin (d i) → ℂ) ω :=
          (algebraicLineBundleCore_isHolomorphic _ _).1 (d i)
        haveI : (generalAnalyticLineBundle (ComplexPoint.openScheme X (U i))
            ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback
              (ComplexPoint.openInclusion X (U i)).left).obj
              ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback f.left).obj
                L))).IsContMDiff 𝓘(ℂ, Fin e' → ℂ) ω :=
          (algebraicLineBundleCore_isHolomorphic _ _).1 e'
        have hLi : AlgebraicTopology.Singular.cohomologyMap ℤ 2
            (TopCat.ofHom (Point.continuousMap (ComplexPoint.openInclusion X (U i)))) cX =
            integralFirstChernClass (d i)
              (ComplexPoint (ComplexPoint.openScheme X (U i)))
              ((generalAnalyticLineBundle (ComplexPoint.openScheme X (U i))
                ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback
                  (ComplexPoint.openInclusion X (U i)).left).obj
                  ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback f.left).obj
                    L))).Fiber) :=
          congrFun hcX i
        calc AlgebraicTopology.Singular.cohomologyMap ℤ 2
              (TopCat.ofHom (Point.continuousMap (ComplexPoint.openInclusion X (U i)))) cX
            = integralFirstChernClass (d i)
                (ComplexPoint (ComplexPoint.openScheme X (U i)))
                ((generalAnalyticLineBundle (ComplexPoint.openScheme X (U i))
                  ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback
                    (ComplexPoint.openInclusion X (U i)).left).obj
                    ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback f.left).obj
                      L))).Fiber) := hLi
          _ = integralFirstChernClass e'
                (ComplexPoint (ComplexPoint.openScheme X (U i)))
                ((generalAnalyticLineBundle (ComplexPoint.openScheme X (U i))
                  ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback
                    (ComplexPoint.openInclusion X (U i)).left).obj
                    ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback f.left).obj
                      L))).Fiber) :=
            hChernDim
              ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback
                (ComplexPoint.openInclusion X (U i)).left).obj
                ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback f.left).obj L))
              (p := d i) (q := e')
          _ = AlgebraicTopology.Singular.cohomologyMap ℤ 2
                (TopCat.ofHom (Point.continuousMap (ComplexPoint.openInclusion X (U i))))
                (integralFirstChernClass e' (ComplexPoint X)
                  ((generalAnalyticLineBundle X
                    ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback f.left).obj L)).Fiber)) :=
            (hR (ComplexPoint.openInclusion X (U i))
              ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback f.left).obj L) e').symm
    refine ⟨?_, ?_⟩
    · exact hA
    · exact hA.trans hIso
  · intro d' _
    haveI : (generalAnalyticLineBundle Y L).IsContMDiff 𝓘(ℂ, Fin d' → ℂ) ω :=
      (algebraicLineBundleCore_isHolomorphic Y L).1 d'
    have hB : cY = integralFirstChernClass d' (ComplexPoint Y)
          (generalAnalyticLineBundle Y L).Fiber := by
      apply hBijY.1
      funext j
      haveI : SmoothOfRelativeDimension (de j) ((V j).ι ≫ Y.hom) := hVdim j
      haveI : SmoothOfRelativeDimension (de j) (ComplexPoint.openScheme Y (V j)).hom :=
        inferInstanceAs (SmoothOfRelativeDimension (de j) ((V j).ι ≫ Y.hom))
      haveI : T2Space (ComplexPoint (ComplexPoint.openScheme Y (V j))) :=
        (ComplexPoint.isOpenEmbedding_map_open Y (V j)).t2Space
      haveI : SecondCountableTopology
          (ComplexPoint (ComplexPoint.openScheme Y (V j))) :=
        (ComplexPoint.isOpenEmbedding_map_open Y (V j)).isEmbedding.secondCountableTopology
      haveI : SmoothOfRelativeDimension d' (ComplexPoint.openScheme Y (V j)).hom := by
        rw [show (ComplexPoint.openScheme Y (V j)).hom = ((V j).ι ≫ Y.hom) from rfl]
        rw [← Nat.zero_add d']
        exact smoothOfRelativeDimension_comp (n := 0) (m := d') (f := (V j).ι) (g := Y.hom)
      haveI : (generalAnalyticLineBundle (ComplexPoint.openScheme Y (V j))
          ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback
            (ComplexPoint.openInclusion Y (V j)).left).obj L)).IsContMDiff
              𝓘(ℂ, Fin (de j) → ℂ) ω :=
        (algebraicLineBundleCore_isHolomorphic _ _).1 (de j)
      haveI : (generalAnalyticLineBundle (ComplexPoint.openScheme Y (V j))
          ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback
            (ComplexPoint.openInclusion Y (V j)).left).obj L)).IsContMDiff
              𝓘(ℂ, Fin d' → ℂ) ω :=
        (algebraicLineBundleCore_isHolomorphic _ _).1 d'
      have hLj : AlgebraicTopology.Singular.cohomologyMap ℤ 2
          (TopCat.ofHom (Point.continuousMap (ComplexPoint.openInclusion Y (V j)))) cY =
          integralFirstChernClass (de j)
            (ComplexPoint (ComplexPoint.openScheme Y (V j)))
            ((generalAnalyticLineBundle (ComplexPoint.openScheme Y (V j))
              ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback
                (ComplexPoint.openInclusion Y (V j)).left).obj L)).Fiber) :=
        congrFun hcY j
      calc AlgebraicTopology.Singular.cohomologyMap ℤ 2
            (TopCat.ofHom (Point.continuousMap (ComplexPoint.openInclusion Y (V j)))) cY
          = integralFirstChernClass (de j)
              (ComplexPoint (ComplexPoint.openScheme Y (V j)))
              ((generalAnalyticLineBundle (ComplexPoint.openScheme Y (V j))
                ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback
                  (ComplexPoint.openInclusion Y (V j)).left).obj L)).Fiber) := hLj
        _ = integralFirstChernClass d'
              (ComplexPoint (ComplexPoint.openScheme Y (V j)))
              ((generalAnalyticLineBundle (ComplexPoint.openScheme Y (V j))
                ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback
                  (ComplexPoint.openInclusion Y (V j)).left).obj L)).Fiber) :=
          hChernDim
            ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback
              (ComplexPoint.openInclusion Y (V j)).left).obj L)
            (p := de j) (q := d')
        _ = AlgebraicTopology.Singular.cohomologyMap ℤ 2
              (TopCat.ofHom (Point.continuousMap (ComplexPoint.openInclusion Y (V j))))
              (integralFirstChernClass d' (ComplexPoint Y)
                (generalAnalyticLineBundle Y L).Fiber) :=
          (hR (ComplexPoint.openInclusion Y (V j)) L d').symm
    exact hB
  · haveI : ∀ j, SmoothOfRelativeDimension (d j) (ComplexPoint.openScheme X (U j)).hom :=
      fun j => inferInstanceAs (SmoothOfRelativeDimension (d j) ((U j).ι ≫ X.hom))
    haveI : ∀ j, SmoothOfRelativeDimension (d j) ((U j).ι ≫ X.hom) := fun j => hUdim j
    haveI : ∀ j, T2Space (ComplexPoint (ComplexPoint.openScheme X (U j))) :=
      fun j => (ComplexPoint.isOpenEmbedding_map_open X (U j)).t2Space
    haveI : ∀ j, SecondCountableTopology (ComplexPoint (ComplexPoint.openScheme X (U j))) :=
      fun j => (ComplexPoint.isOpenEmbedding_map_open X (U j)).isEmbedding.secondCountableTopology
    haveI : ∀ j, (generalAnalyticLineBundle (ComplexPoint.openScheme X (U j))
        ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback
          (ComplexPoint.openInclusion X (U j)).left).obj
          ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback
            f.left).obj L))).IsContMDiff
            𝓘(ℂ, Fin (d j) → ℂ) ω :=
      fun j => (algebraicLineBundleCore_isHolomorphic _ _).1 (d j)
    haveI : ∀ j, SmoothOfRelativeDimension (de j) (ComplexPoint.openScheme Y (V j)).hom :=
      fun j => inferInstanceAs (SmoothOfRelativeDimension (de j) ((V j).ι ≫ Y.hom))
    haveI : ∀ j, T2Space (ComplexPoint (ComplexPoint.openScheme Y (V j))) :=
      fun j => (ComplexPoint.isOpenEmbedding_map_open Y (V j)).t2Space
    haveI : ∀ j, SecondCountableTopology (ComplexPoint (ComplexPoint.openScheme Y (V j))) :=
      fun j => (ComplexPoint.isOpenEmbedding_map_open Y (V j)).isEmbedding.secondCountableTopology
    haveI : ∀ j, (generalAnalyticLineBundle (ComplexPoint.openScheme Y (V j))
        ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback
          (ComplexPoint.openInclusion Y (V j)).left).obj L)).IsContMDiff
            𝓘(ℂ, Fin (de j) → ℂ) ω :=
      fun j => (algebraicLineBundleCore_isHolomorphic _ _).1 (de j)
    exact analyticChernFunctorialityGlobal X Y f L n U d hUcl hUpair hUcover hUdim m V de hVcl
      hVpair hVcover hVdim cX cY (fun j => congrFun hcX j) (fun j => congrFun hcY j)
  · haveI : ∀ j, SmoothOfRelativeDimension (d j) (ComplexPoint.openScheme X (U j)).hom :=
      fun j => inferInstanceAs (SmoothOfRelativeDimension (d j) ((U j).ι ≫ X.hom))
    haveI : ∀ j, SmoothOfRelativeDimension (d j) ((U j).ι ≫ X.hom) := fun j => hUdim j
    haveI : ∀ j, T2Space (ComplexPoint (ComplexPoint.openScheme X (U j))) :=
      fun j => (ComplexPoint.isOpenEmbedding_map_open X (U j)).t2Space
    haveI : ∀ j, SecondCountableTopology (ComplexPoint (ComplexPoint.openScheme X (U j))) :=
      fun j => (ComplexPoint.isOpenEmbedding_map_open X (U j)).isEmbedding.secondCountableTopology
    haveI : ∀ j, (generalAnalyticLineBundle (ComplexPoint.openScheme X (U j))
        ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback
          (ComplexPoint.openInclusion X (U j)).left).obj
          ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback
            f.left).obj L))).IsContMDiff
            𝓘(ℂ, Fin (d j) → ℂ) ω :=
      fun j => (algebraicLineBundleCore_isHolomorphic _ _).1 (d j)
    haveI : ∀ j, SmoothOfRelativeDimension (de j) (ComplexPoint.openScheme Y (V j)).hom :=
      fun j => inferInstanceAs (SmoothOfRelativeDimension (de j) ((V j).ι ≫ Y.hom))
    haveI : ∀ j, T2Space (ComplexPoint (ComplexPoint.openScheme Y (V j))) :=
      fun j => (ComplexPoint.isOpenEmbedding_map_open Y (V j)).t2Space
    haveI : ∀ j, SecondCountableTopology (ComplexPoint (ComplexPoint.openScheme Y (V j))) :=
      fun j => (ComplexPoint.isOpenEmbedding_map_open Y (V j)).isEmbedding.secondCountableTopology
    haveI : ∀ j, (generalAnalyticLineBundle (ComplexPoint.openScheme Y (V j))
        ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback
          (ComplexPoint.openInclusion Y (V j)).left).obj L)).IsContMDiff
            𝓘(ℂ, Fin (de j) → ℂ) ω :=
      fun j => (algebraicLineBundleCore_isHolomorphic _ _).1 (de j)
    rw [analyticChernFunctorialityGlobal X Y f L n U d hUcl hUpair hUcover hUdim m V de hVcl
      hVpair hVcover hVdim cX cY (fun j => congrFun hcX j) (fun j => congrFun hcY j)]
    exact integralCoefficientMap_cochainModelComparison_natural 2 (TopCat.ofHom (Point.continuousMap f)) cY

end HodgeAtoms

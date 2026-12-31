module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.sheaf_singular_comparison.integral_first_chern_class
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.integral_coefficient_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.algebraic_line_bundle_core_is_holomorphic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.rational_equivalence_and_proper_pushforward.section_divisor_class_independent.fiber_divisor_resolved_class.analytic_pullback_bundle_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.rational_equivalence_and_proper_pushforward.section_divisor_class_independent.fiber_divisor_resolved_class.analytic_chern_global_gluing
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.rational_equivalence_and_proper_pushforward.section_divisor_class_independent.fiber_divisor_resolved_class.analytic_chern_helpers
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.Open
public import TauCeti.AlgebraicGeometry.LineBundle.Pullback
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.Geometry.Manifold.Diffeomorph
public import HodgeAtoms.Nodes.def.ROOT.nonempty.noether_lefschetz_general.hyperplane_class.hyperplane_cycle_class.cochain_model_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.blowup_cohomology_basis.ordinary_blowup_cohomology_splitting.rational_to_complex_operation_compatibility.exceptional_divisor_submanifold.closed_immersion_submanifold.jacobian_manifold_charts_public.separated_analytic_points_t2
import Mathlib.Algebra.Category.ModuleCat.FilteredColimits

/-!
# Analytic pullback of line bundles and naturality of the first Chern class

For a morphism `f : X ⟶ Y` of smooth separated schemes of finite type over `ℂ` and an invertible
sheaf `L` on `Y`, the analytification `(f^* L)^an` and the analytic pullback `f(ℂ)^* (L^an)` are
isomorphic holomorphic line bundles on `X(ℂ)`, and their integral and rational singular first Chern
classes defined via the exponential sequence `0 → ℤ → O → O^* → 0` and the canonical constant-sheaf
comparison satisfy `c₁((f^* L)^an) = f(ℂ)^* c₁(L^an)`.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace

-- `ModuleCat ℤ` with its `ℤ`-linear structure as a category of modules, as in
-- `integralCoefficientMap`.
attribute [local instance 2000] ModuleCat.Algebra.instLinear
open TopologicalSpace.Opens
open scoped Manifold ContDiff

namespace HodgeAtoms


/-- Let `X` and `Y` be smooth separated schemes of finite type over `ℂ`, let `f : X ⟶ Y` be a
morphism of `ℂ`-schemes, and let `f(ℂ) : X(ℂ) → Y(ℂ)` be the induced continuous map of Hausdorff
second-countable spaces of complex points. Let `L` be an invertible sheaf on `Y`, and write `M^an`
(`generalAnalyticLineBundle`) for the analytic line bundle associated to an invertible sheaf `M`,
whose complex-manifold and holomorphic vector-bundle structures are defined on every open subscheme
of constant smooth relative dimension over `ℂ` (and globally whenever the base scheme has constant
smooth relative dimension). For any complex manifold of constant complex dimension, define the
integral singular first Chern class `integralFirstChernClass` of a holomorphic line bundle as the
image under the canonical constant-sheaf comparison `H^2(-, ℤ_-) ≃ H^2_sing(-, ℤ)` of the
connecting class of the holomorphic exponential sequence `0 → ℤ → O → O^* → 0` (second map
`h ↦ exp(2πih)`). Then: (1) `(f^* L)^an` and `f(ℂ)^*(L^an)` are isomorphic complex line bundles on
`X(ℂ)` via fiberwise continuous `ℂ`-linear equivalences `e_fiber` and a compatible total-space
homeomorphism `Φ` over `X(ℂ)` that is biholomorphic (`ContMDiff` in both directions) on every open
subscheme `U ⊆ X` of constant smooth relative dimension `e` as well as globally on `X(ℂ)` whenever
`X` has constant smooth relative dimension `e`; (2) whenever `X` and `Y` have constant smooth
relative dimensions `e` and `d` over `ℂ`, the global integral singular first Chern classes satisfy
`c₁((f^* L)^an) = c₁(f(ℂ)^*(L^an))` and `c₁((f^* L)^an) = f(ℂ)^* c₁(L^an)` in `H^2_sing(X(ℂ), ℤ)`,
and the same equality holds in rational singular cohomology after applying the canonical coefficient
change (`integralCoefficientMap` composed with `cochainModelComparison ℤ`); and (3) globally
on `X(ℂ)` and `Y(ℂ)` (without assuming globally constant relative dimensions), there exist integral
singular cohomology classes `cX ∈ H^2_sing(X(ℂ), ℤ)` and `cY ∈ H^2_sing(Y(ℂ), ℤ)` such that on
every clopen subscheme `U ⊆ X` of constant smooth relative dimension `e` the restriction of `cX` to
`U(ℂ)` equals both `c₁(((f^* L)|_U)^an)` and `c₁(f(ℂ)^*(L^an)|_{U(ℂ)})`, on every clopen subscheme
`V ⊆ Y` of constant smooth relative dimension `d` the restriction of `cY` to `V(ℂ)` equals
`c₁((L|_V)^an)`, whenever `X` (respectively `Y`) has constant smooth relative dimension `e`
(respectively `d`) one has `cX = c₁((f^* L)^an) = c₁(f(ℂ)^*(L^an))` (respectively `cY = c₁(L^an)`),
and `cX = f(ℂ)^* cY` in `H^2_sing(X(ℂ), ℤ)` as well as in rational singular cohomology after
applying the canonical coefficient change. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.rational_equivalence_and_proper_pushforward.section_divisor_class_independent.fiber_divisor_resolved_class.analytic_pullback_chern_class"]
theorem analytic_pullback_chern_class
    (X Y : Over (Spec ↧ℂ))
    [Smooth X.hom] [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [IsSeparated X.hom]
    [Smooth Y.hom] [LocallyOfFiniteType Y.hom] [QuasiCompact Y.hom] [IsSeparated Y.hom]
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
    ∃ (_ : T2Space (ComplexPoint X)) (_ : T2Space (ComplexPoint Y)),
      (∃ (e_fiber : ∀ x : ComplexPoint X,
            LX.Fiber x ≃L[ℂ]
              ((Point.continuousMap f : ComplexPoint X → ComplexPoint Y) *ᵖ LY.Fiber) x)
          (Φ : Bundle.TotalSpace ℂ LX.Fiber ≃ₜ
            Bundle.TotalSpace ℂ
              ((Point.continuousMap f : ComplexPoint X → ComplexPoint Y) *ᵖ LY.Fiber)),
        (∀ p : Bundle.TotalSpace ℂ LX.Fiber,
          Φ p = ⟨p.proj, e_fiber p.proj p.snd⟩) ∧
        (∀ q : Bundle.TotalSpace ℂ
            ((Point.continuousMap f : ComplexPoint X → ComplexPoint Y) *ᵖ LY.Fiber),
          Φ.symm q = ⟨q.proj, (e_fiber q.proj).symm q.snd⟩) ∧
        (∀ (U : X.left.Opens) (e : ℕ) [SmoothOfRelativeDimension e (U.ι ≫ X.hom)],
          let XU := ComplexPoint.openScheme X U
          let incU : XU ⟶ X := ComplexPoint.openInclusion X U
          let fU : XU ⟶ Y := incU ≫ f
          letI : SmoothOfRelativeDimension e XU.hom :=
            inferInstanceAs (SmoothOfRelativeDimension e (U.ι ≫ X.hom))
          letI : ContMDiffVectorBundle ω ℂ
              ((Point.continuousMap incU : ComplexPoint XU → ComplexPoint X) *ᵖ LX.Fiber)
              𝓘(ℂ, Fin e → ℂ) :=
            (algebraicLineBundleCore_isHolomorphic X fL).2 XU incU e
          letI : ContMDiffVectorBundle ω ℂ
              ((Point.continuousMap fU : ComplexPoint XU → ComplexPoint Y) *ᵖ LY.Fiber)
              𝓘(ℂ, Fin e → ℂ) :=
            (algebraicLineBundleCore_isHolomorphic Y L).2 XU fU e
          ContMDiff ((𝓘(ℂ, Fin e → ℂ)).prod 𝓘(ℂ)) ((𝓘(ℂ, Fin e → ℂ)).prod 𝓘(ℂ)) ω
            (fun p : Bundle.TotalSpace ℂ
                ((Point.continuousMap incU : ComplexPoint XU → ComplexPoint X) *ᵖ LX.Fiber) =>
              (⟨p.proj, e_fiber (Point.continuousMap incU p.proj) p.snd⟩ :
                Bundle.TotalSpace ℂ
                  ((Point.continuousMap fU : ComplexPoint XU → ComplexPoint Y) *ᵖ LY.Fiber))) ∧
          ContMDiff ((𝓘(ℂ, Fin e → ℂ)).prod 𝓘(ℂ)) ((𝓘(ℂ, Fin e → ℂ)).prod 𝓘(ℂ)) ω
            (fun q : Bundle.TotalSpace ℂ
                ((Point.continuousMap fU : ComplexPoint XU → ComplexPoint Y) *ᵖ LY.Fiber) =>
              (⟨q.proj, (e_fiber (Point.continuousMap incU q.proj)).symm q.snd⟩ :
                Bundle.TotalSpace ℂ
                  ((Point.continuousMap incU : ComplexPoint XU → ComplexPoint X) *ᵖ LX.Fiber)))) ∧
        (∀ (e : ℕ) [SmoothOfRelativeDimension e X.hom],
          letI : LX.IsContMDiff 𝓘(ℂ, Fin e → ℂ) ω :=
            (algebraicLineBundleCore_isHolomorphic X fL).1 e
          letI : ContMDiffVectorBundle ω ℂ
              ((Point.continuousMap f : ComplexPoint X → ComplexPoint Y) *ᵖ LY.Fiber)
              𝓘(ℂ, Fin e → ℂ) :=
            (algebraicLineBundleCore_isHolomorphic Y L).2 X f e
          ContMDiff ((𝓘(ℂ, Fin e → ℂ)).prod 𝓘(ℂ)) ((𝓘(ℂ, Fin e → ℂ)).prod 𝓘(ℂ)) ω Φ ∧
          ContMDiff ((𝓘(ℂ, Fin e → ℂ)).prod 𝓘(ℂ)) ((𝓘(ℂ, Fin e → ℂ)).prod 𝓘(ℂ)) ω Φ.symm)) ∧
      (∀ (e d : ℕ) [SmoothOfRelativeDimension e X.hom] [SmoothOfRelativeDimension d Y.hom],
        letI : LX.IsContMDiff 𝓘(ℂ, Fin e → ℂ) ω :=
          (algebraicLineBundleCore_isHolomorphic X fL).1 e
        letI : LY.IsContMDiff 𝓘(ℂ, Fin d → ℂ) ω :=
          (algebraicLineBundleCore_isHolomorphic Y L).1 d
        letI : ContMDiffVectorBundle ω ℂ
            ((Point.continuousMap f : ComplexPoint X → ComplexPoint Y) *ᵖ LY.Fiber)
            𝓘(ℂ, Fin e → ℂ) :=
          (algebraicLineBundleCore_isHolomorphic Y L).2 X f e
        integralFirstChernClass e (ComplexPoint X) LX.Fiber =
          integralFirstChernClass e (ComplexPoint X)
            ((Point.continuousMap f : ComplexPoint X → ComplexPoint Y) *ᵖ LY.Fiber) ∧
        integralFirstChernClass e (ComplexPoint X) LX.Fiber =
          AlgebraicTopology.Singular.cohomologyMap ℤ 2 f_top
            (integralFirstChernClass d (ComplexPoint Y) LY.Fiber) ∧
        (integralCoefficientMap (TopCat.of (ComplexPoint X)) 2).hom
            ((cochainModelComparison ℤ (TopCat.of (ComplexPoint X)) 2).hom
              (integralFirstChernClass e (ComplexPoint X) LX.Fiber)) =
          ((forget₂ (ModuleCat ℚ) AddCommGrpCat).map
            (TopCat.singularCohomologyMap (R := ModuleCat.of ℚ ℚ) (k := ℚ)
              (M := ModuleCat.of ℚ ℚ) f_top 2)).hom
            ((integralCoefficientMap (TopCat.of (ComplexPoint Y)) 2).hom
              ((cochainModelComparison ℤ (TopCat.of (ComplexPoint Y)) 2).hom
                (integralFirstChernClass d (ComplexPoint Y) LY.Fiber)))) ∧
      (∃ (cX : AlgebraicTopology.Singular.Cohomology ℤ (TopCat.of (ComplexPoint X)) 2)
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
              ((cochainModelComparison ℤ (TopCat.of (ComplexPoint Y)) 2).hom cY))) := by
  -- Step 0: Hausdorffness and second-countability of X(ℂ) and Y(ℂ).
  haveI hT2X : T2Space (ComplexPoint X) := separated_analytic_points_t2 X
  haveI hT2Y : T2Space (ComplexPoint Y) := separated_analytic_points_t2 Y
  have : SecondCountableTopology (ComplexPoint X) :=
    generalAnalyticLineBundle_finite_type_second_countable X
  have : SecondCountableTopology (ComplexPoint Y) :=
    generalAnalyticLineBundle_finite_type_second_countable Y
  refine ⟨hT2X, hT2Y, ?_, ?_, ?_⟩
  · exact analytic_pullback_bundle_iso X Y f L
  · intro e d _ _
    have : (generalAnalyticLineBundle X
        ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback f.left).obj L)).IsContMDiff
        𝓘(ℂ, Fin e → ℂ) ω :=
      (algebraicLineBundleCore_isHolomorphic X
        ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback f.left).obj L)).1 e
    have : (generalAnalyticLineBundle Y L).IsContMDiff 𝓘(ℂ, Fin d → ℂ) ω :=
      (algebraicLineBundleCore_isHolomorphic Y L).1 d
    have : ContMDiffVectorBundle ω ℂ
        ((Point.continuousMap f : ComplexPoint X → ComplexPoint Y) *ᵖ
          (generalAnalyticLineBundle Y L).Fiber)
        𝓘(ℂ, Fin e → ℂ) :=
      (algebraicLineBundleCore_isHolomorphic Y L).2 X f e
    obtain ⟨e_fib, Φ, _, hΦsymm, _, hΦhol⟩ := analytic_pullback_bundle_iso X Y f L
    have h1 : integralFirstChernClass e (ComplexPoint X)
          (generalAnalyticLineBundle X
            ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback f.left).obj L)).Fiber =
        integralFirstChernClass e (ComplexPoint X)
          ((Point.continuousMap f : ComplexPoint X → ComplexPoint Y) *ᵖ
            (generalAnalyticLineBundle Y L).Fiber) := by
      refine integralFirstChernClass_of_bundleEquiv e (ComplexPoint X) _ _ e_fib ?_
      have hinv := (hΦhol e).2
      refine hinv.congr ?_
      intro q
      exact (hΦsymm q).symm
    let fHol : ContMDiffMap 𝓘(ℂ, Fin e → ℂ) 𝓘(ℂ, Fin d → ℂ)
        (ComplexPoint X) (ComplexPoint Y) ω :=
      ⟨Point.map f, complexPoint_map_contMDiff X Y f e d⟩
    have h2 : integralFirstChernClass e (ComplexPoint X)
          ((Point.continuousMap f : ComplexPoint X → ComplexPoint Y) *ᵖ
            (generalAnalyticLineBundle Y L).Fiber) =
        AlgebraicTopology.Singular.cohomologyMap ℤ 2 (TopCat.ofHom (Point.continuousMap f))
          (integralFirstChernClass d (ComplexPoint Y) (generalAnalyticLineBundle Y L).Fiber) :=
      integralFirstChernClass_pullback e d (ComplexPoint X) (ComplexPoint Y) fHol
        (generalAnalyticLineBundle Y L).Fiber
    have h12 := h1.trans h2
    refine ⟨h1, h12, ?_⟩
    rw [h12]
    exact integralCoefficientMap_cochainModelComparison_natural 2
      (TopCat.ofHom (Point.continuousMap f)) _
  · exact analytic_chern_global_gluing X Y f L

end HodgeAtoms

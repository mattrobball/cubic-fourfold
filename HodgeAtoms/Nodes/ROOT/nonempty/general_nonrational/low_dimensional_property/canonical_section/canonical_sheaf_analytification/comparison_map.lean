module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.general_analytic_line_bundle_of_invertible_sheaf
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.dolbeault_cohomology.holomorphic_form_sheaf
public import TauCeti.AlgebraicGeometry.Modules.Differentials.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.canonical_section.canonical_sheaf_analytification.comparison_map.comparisonSectionsExist
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.canonical_section.canonical_sheaf_analytification.comparison_map.comparisonMapExist
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.functorial_line_bundle_analytification.carrier_public.analytificationOfModule
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.blowup_cohomology_basis.ordinary_blowup_cohomology_splitting.rational_to_complex_operation_compatibility.exceptional_divisor_submanifold.closed_immersion_submanifold.jacobian_manifold_charts_public.separated_analytic_points_t2
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.dolbeault_cohomology.holomorphic_form_sheaf_public.holomorphicFormSheaf
public import Mathlib.Algebra.Category.Grp.Adjunctions
public import Mathlib.CategoryTheory.FintypeCat
public import Mathlib.CategoryTheory.Triangulated.HomologicalFunctor
public import Mathlib.Topology.Sheaves.Abelian


@[expose] public section

open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace
open scoped Manifold ContDiff HodgeAtoms.ExteriorPower

namespace HodgeAtoms

/-- The comparison map `φ₁ : (Ω¹_{X/ℂ})^{an} → Ω¹_{X^{an},hol}` for a smooth complex
algebraic variety `Y`, with `X^{an}` represented by `ComplexPoint Y`,
`Ω¹_{X^{an},hol}` by `holomorphicFormSheaf m 1`, and the source by
`HodgeAtoms.analytificationOfModule Y m` applied to the sheaf
`Scheme.relativeDifferentials ℂ Y.left` of Kähler differentials. That sheaf is
the English `F^{an} = f^{-1}F ⊗_{f^{-1}𝒪_X} 𝒪_{X^{an}}` with `F = Ω¹_{X/ℂ}`.

The holomorphic differential `d_hol(g ∘ f)` is the section `s V g W hW` of
`Ω¹_{X^{an},hol}` over every analytic open `W ⊆ f^{-1}(V)`, characterized by its
Jacobian point-values; it is unique with those values. The morphism `φ₁` is the
unique `𝒪_{X^{an}}`-linear map of sheaves of modules with
`φ₁((dg) ⊗ a) = a • d_hol(g ∘ f)` on `W`, for every open `V` of `Y.left`, every
regular `g` on `V`, every `W ⊆ f^{-1}(V)` and every holomorphic `a` on `W`.

Here `(dg) ⊗ a` is the section `a • (restriction of the analytification of `dg`
to `W`)`: the unit `L ⟶ pushforward(pullback L)` of the pullback ⊣ pushforward
adjunction sends `dg` to the section over `f^{-1}(V)` corresponding to
`dg ⊗ 1`, which is then restricted to `W` and scaled by `a`. -/
@[blueprint "ROOT.nonempty.general_nonrational.low_dimensional_property.canonical_section.canonical_sheaf_analytification.comparison_map"]
theorem analytificationComparisonMap
    (Y : Over (Spec ↧ℂ)) (m : ℕ)
    [IsSeparated Y.hom] [LocallyOfFiniteType Y.hom] [QuasiCompact Y.hom]
    [SmoothOfRelativeDimension m Y.hom] :
    let f : TopCat.of (AlgebraicGeometry.ComplexPoint Y) ⟶ Y.left.toTopCat :=
      TopCat.ofHom ⟨Point.underlying,
        AlgebraicGeometry.ComplexPoint.continuous_underlying_to_zariski Y⟩
    letI : (Opens.map f).IsContinuous (Opens.grothendieckTopology Y.left)
        (Opens.grothendieckTopology (TopCat.of (AlgebraicGeometry.ComplexPoint Y))) := by
      apply Functor.isContinuous_of_coverPreserving
      · exact compatiblePreserving_opens_map f
      · exact coverPreserving_opens_map f
    let φ_Y := pointwiseEvaluationRingSheafMorphism Y m f rfl
    letI : (PresheafOfModules.pushforward φ_Y.hom).IsRightAdjoint :=
      PresheafOfModules.instIsRightAdjointPushforward _
    letI : (SheafOfModules.pushforward φ_Y).IsRightAdjoint :=
      SheafOfModules.instIsRightAdjointPushforward φ_Y
    let L := AlgebraicGeometry.Scheme.relativeDifferentials ℂ Y.left
    letI : T2Space (AlgebraicGeometry.ComplexPoint Y) := separated_analytic_points_t2 Y
    letI : SecondCountableTopology (AlgebraicGeometry.ComplexPoint Y) :=
      generalAnalyticLineBundle_finite_type_second_countable Y
    let Z := (holomorphicExteriorCotangentBundle m 1
      (E := Fin m → ℂ) (by simp) (AlgebraicGeometry.ComplexPoint Y)).1
    letI : Z.IsContMDiff (modelWithCornersSelf ℂ (Fin m → ℂ)) ω :=
      ⟨(holomorphicExteriorCotangentBundle m 1
        (E := Fin m → ℂ) (by simp) (AlgebraicGeometry.ComplexPoint Y)).2.1⟩
    letI : FiniteDimensional ℂ ((Fin m → ℂ) [⋀^Fin 1]→L[ℂ] ℂ) :=
      finiteDimensionalContinuousAlternatingMap ℂ (Fin m → ℂ) ℂ (Fin 1)
    ∃ s : ∀ (V : Y.left.Opens) (g : Γ(Y.left, V)) (W : Opens (AlgebraicGeometry.ComplexPoint Y)),
        ((W : Set (AlgebraicGeometry.ComplexPoint Y)) ⊆ Point.overOpen V) →
        (holomorphicFormSheaf m 1 (AlgebraicGeometry.ComplexPoint Y)).val.obj (op W),
      (∀ (V : Y.left.Opens) (g : Γ(Y.left, V)) (W : Opens (AlgebraicGeometry.ComplexPoint Y))
        (hW : ((W : Set (AlgebraicGeometry.ComplexPoint Y)) ⊆ Point.overOpen V))
        (z : W) (v : Fin 1 → (Fin m → ℂ)),
        (exteriorCotangentToAlternating (E := Fin m → ℂ) 1
          (TauCeti.holomorphicSectionSheaf.toFun 𝓘(ℂ, Fin m → ℂ)
            (⋀[ℂ]^1 ((Fin m → ℂ) →L[ℂ] ℂ)) Z.Fiber (s V g W hW) z)) v =
        mfderiv 𝓘(ℂ, Fin m → ℂ) 𝓘(ℂ, ℂ) (Point.evaluate V g) z.val (v 0)) ∧
      (∀ (V : Y.left.Opens) (g : Γ(Y.left, V)) (W : Opens (AlgebraicGeometry.ComplexPoint Y))
        (hW : ((W : Set (AlgebraicGeometry.ComplexPoint Y)) ⊆ Point.overOpen V))
        (s' : (holomorphicFormSheaf m 1 (AlgebraicGeometry.ComplexPoint Y)).val.obj (op W)),
        (∀ (z : W) (v : Fin 1 → (Fin m → ℂ)),
          (exteriorCotangentToAlternating (E := Fin m → ℂ) 1
            (TauCeti.holomorphicSectionSheaf.toFun 𝓘(ℂ, Fin m → ℂ)
              (⋀[ℂ]^1 ((Fin m → ℂ) →L[ℂ] ℂ)) Z.Fiber s' z)) v =
          mfderiv 𝓘(ℂ, Fin m → ℂ) 𝓘(ℂ, ℂ) (Point.evaluate V g) z.val (v 0)) →
        s' = s V g W hW) ∧
    ∃! φ : (HodgeAtoms.analytificationOfModule Y m L) ⟶
        (holomorphicFormSheaf m 1 (AlgebraicGeometry.ComplexPoint Y)),
      ∀ (V : Y.left.Opens) (g : Γ(Y.left, V)) (W : Opens (AlgebraicGeometry.ComplexPoint Y))
        (hW : ((W : Set (AlgebraicGeometry.ComplexPoint Y)) ⊆ Point.overOpen V)),
        ∀ (a : ((sheafCompose (Opens.grothendieckTopology (AlgebraicGeometry.ComplexPoint Y))
              (forget₂ CommRingCat RingCat)).obj
              (TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin m → ℂ)
                (AlgebraicGeometry.ComplexPoint Y))).obj.obj (op W)),
        φ.val.app (op W)
          (a • (((SheafOfModules.pullback φ_Y).obj L).val.map
            (homOfLE (show (W : Opens (AlgebraicGeometry.ComplexPoint Y)) ≤ (Opens.map f).obj V from hW)).op
            (((SheafOfModules.pullbackPushforwardAdjunction φ_Y).unit.app L).val.app
              (op V) ((Scheme.universalDerivation ℂ Y.left).d g)))) =
        a • s V g W hW := by
  obtain ⟨s, hs⟩ := comparisonSectionsExist Y m
  obtain ⟨φ, hφ⟩ := comparisonMapExist Y m s hs
  exact ⟨s, hs.1, ⟨hs.2, ⟨φ, hφ⟩⟩⟩

end HodgeAtoms

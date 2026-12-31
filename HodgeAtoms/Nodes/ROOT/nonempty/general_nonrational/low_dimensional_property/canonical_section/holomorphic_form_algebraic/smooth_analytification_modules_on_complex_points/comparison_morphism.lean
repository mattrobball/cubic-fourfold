module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.low_degree_hodge_dimensions.coherent_dolbeault_comparison.scheme_lft_of_over_complex
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.canonical_section.gaga_global_sections.complex_point_evaluation_hom
public import Oka.Analytification.GAGA.SheafAnalytification
import Oka.Analytification.OverSpec
import Oka.Analytification.GAGA.CohomologyComparisonLinear
import Other.AlgebraicGeometry.ComplexPoint.ClosedImmersion
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.canonical_section.holomorphic_form_algebraic.smooth_analytification_modules_on_complex_points.chart_local_model
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.canonical_section.holomorphic_form_algebraic.smooth_analytification_modules_on_complex_points.evaluation_c_linear

public section

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open scoped Manifold ContDiff Topology

namespace HodgeAtoms

/-- Regular evaluation factors through Oka's analytification by a morphism of locally ringed
spaces with underlying map the inverse of the complex-point homeomorphism. -/
@[blueprint "smooth_complex_point_comparison_morphism"]
theorem smoothComplexPointComparisonMorphism
    (Y : Over (Spec (CommRingCat.of ℂ))) (m : ℕ) [SmoothOfRelativeDimension m Y.hom]
    (hLFT : LocallyOfFiniteType Y.hom) :
    let T := schemeLFTOfOverComplex Y hLFT
    ∀ (e : (ComplexAnalytic.analytification.obj T).toLocallyRingedSpace.toTopCat ≃ₜ ComplexPoint Y),
      (∀ x, (ComplexAnalytic.analytificationπLRS T).base x = (e x).underlying) →
      ∃ q : complexPointLocallyRingedSpace Y m ⟶
          (ComplexAnalytic.analytification.obj T).toLocallyRingedSpace,
        q.base = (TopCat.isoOfHomeo e).inv ∧
        q ≫ ComplexAnalytic.analytificationπLRS T = complexPointEvaluationHom Y m := by
  dsimp only
  intro e he
  haveI : LocallyOfFiniteType Y.hom := hLFT
  -- The constant `ℂ`-algebra structure on the complex-point space.
  let α : ℂ →+* (complexPointLocallyRingedSpace Y m).presheaf.obj (op ⊤) :=
    Manifold.constHom ℂ (Fin m → ℂ) (ComplexPoint Y)
  -- Chart piece: every complex point has a neighbourhood cut out (by no equations)
  -- inside an open of `ℂ^m`, compatibly with constants.
  have hlm : ∀ x : complexPointLocallyRingedSpace Y m, ∃ (U : OpenNhds x) (n k : ℕ)
      (V : Opens (complexAffineSpace n))
      (i : (complexPointLocallyRingedSpace Y m).restrict U.1.isOpenEmbedding ⟶
        (complexAffineSpace n).restrict V.isOpenEmbedding)
      (f : Fin k → ((complexAffineSpace n).restrict
        V.isOpenEmbedding).presheaf.obj (op ⊤)),
      ComplexAnalytic.IsCutOutBy i f ∧
        ComplexAnalytic.IsCLinearHom i
          ((complexPointLocallyRingedSpace Y m).resAlgMap α U.1)
          (ComplexAnalytic.constantsAlgMap n V) := by
    intro x
    exact smoothComplexPointChartLocalModel Y m x
  -- Package the complex-point space as a complex analytic space.
  let Z : ComplexAnalytic.AnalyticSpace :=
    ⟨complexPointLocallyRingedSpace Y m, α, hlm⟩
  -- Constants piece: regular evaluation is `ℂ`-linear for `α` and the
  -- `ℂ`-algebra structure of `T`.
  have hconst : ComplexAnalytic.IsCLinearHom (complexPointEvaluationHom Y m) α
      (ComplexAnalytic.SchemeLFTℂ.algebraMap (schemeLFTOfOverComplex Y hLFT)) :=
    smoothComplexPointEvaluationCLinear Y m hLFT
  have hover : complexPointEvaluationHom Y m ≫ (schemeLFTOfOverComplex Y hLFT).obj.hom.toLRSHom =
      (complexPointLocallyRingedSpace Y m).toSpecOfAlgMap
        (ComplexAnalytic.uliftAlgMap α) := by
    have h := (ComplexAnalytic.isCLinearHom_iff_comp_toSpecOfAlgMap
      (complexPointEvaluationHom Y m) α
      (ComplexAnalytic.SchemeLFTℂ.algebraMap (schemeLFTOfOverComplex Y hLFT))).mp hconst
    have h2 : (complexPointEvaluationHom Y m) ≫
        (schemeLFTOfOverComplex Y hLFT).obj.hom.toLRSHom =
        (complexPointEvaluationHom Y m) ≫
          (schemeLFTOfOverComplex Y hLFT).obj.left.toLocallyRingedSpace.toSpecOfAlgMap
            (ComplexAnalytic.uliftAlgMap (ComplexAnalytic.SchemeLFTℂ.algebraMap (schemeLFTOfOverComplex Y hLFT))) :=
      congrArg (fun φ => complexPointEvaluationHom Y m ≫ φ)
        (ComplexAnalytic.SchemeLFTℂ.toSpecOfAlgMap_uliftAlgMap _).symm
    exact h2.trans h
  let φOver : ComplexAnalytic.AnalyticSpace.toOverSpec.obj Z ⟶
      ComplexAnalytic.schemeToOverSpec.obj (schemeLFTOfOverComplex Y hLFT).obj :=
    Over.homMk (complexPointEvaluationHom Y m) hover
  let qAn : Z ⟶ ComplexAnalytic.analytification.obj (schemeLFTOfOverComplex Y hLFT) :=
    (ComplexAnalytic.analytificationHomEquiv Z (schemeLFTOfOverComplex Y hLFT)).symm φOver
  have hcomp : qAn.toLRSHom ≫ ComplexAnalytic.analytificationπLRS (schemeLFTOfOverComplex Y hLFT) =
      complexPointEvaluationHom Y m := by
    have hfac := ComplexAnalytic.analytificationHomEquiv_apply qAn
    have hOver : ComplexAnalytic.AnalyticSpace.toOverSpec.map qAn ≫
        ComplexAnalytic.analytificationπ (schemeLFTOfOverComplex Y hLFT) = φOver := by
      rw [← hfac, Equiv.apply_symm_apply]
    have hleft := congrArg Over.Hom.left hOver
    exact hleft
  refine ⟨qAn.toLRSHom, ?_, hcomp⟩
  ext z
  have hz : (e (qAn.toLRSHom.base z)).underlying = z.underlying := by
    have h2 : (qAn.toLRSHom ≫ ComplexAnalytic.analytificationπLRS (schemeLFTOfOverComplex Y hLFT)).base z =
        (complexPointEvaluationHom Y m).base z := by
      rw [congrArg (fun f : (complexPointLocallyRingedSpace Y m) ⟶
        Y.left.toLocallyRingedSpace => f.base) hcomp]
      exact Eq.refl _
    simp only [LocallyRingedSpace.comp_base, ConcreteCategory.comp_apply] at h2
    rw [he, complexPointEvaluationHom_base] at h2
    exact h2
  have hze : e (qAn.toLRSHom.base z) = z :=
    AlgebraicGeometry.ComplexPoint.underlying_injective_of_locallyOfFiniteType hz
  have hqz : qAn.toLRSHom.base z = e.symm z :=
    e.apply_eq_iff_eq_symm_apply.mp hze
  exact hqz


end HodgeAtoms

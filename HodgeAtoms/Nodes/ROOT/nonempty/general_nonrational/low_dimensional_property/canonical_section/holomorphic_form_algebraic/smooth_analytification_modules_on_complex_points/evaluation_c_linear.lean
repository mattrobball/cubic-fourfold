module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.low_degree_hodge_dimensions.coherent_dolbeault_comparison.scheme_lft_of_over_complex
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.canonical_section.gaga_global_sections.complex_point_evaluation_hom
public import Oka.AnalyticSpace.Basic
public import Oka.Analytification.GAGA.CohomologyComparisonLinear
import HodgeAtoms.Nodes.«def».holomorphic_structure_sheaf_hironaka_iso
import HodgeAtoms.Nodes.«def».holomorphic_structure_sheaf_hironaka_iso.api
import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.Manifold
import TauCeti.AlgebraicGeometry.Modules.GlobalSections
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.low_degree_hodge_dimensions.coherent_dolbeault_comparison.scheme_lft_of_over_complex.api

public section

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open scoped Manifold ContDiff

namespace HodgeAtoms

/-- Regular evaluation is `C`-linear from the constant structure on the
complex-point space to the `C`-algebra structure of the associated
locally-finite-type scheme. -/
@[blueprint "smooth_complex_point_evaluation_c_linear"]
theorem smoothComplexPointEvaluationCLinear
    (Y : Over (Spec (CommRingCat.of ℂ))) (m : ℕ) [SmoothOfRelativeDimension m Y.hom]
    (hLFT : LocallyOfFiniteType Y.hom) :
    ComplexAnalytic.IsCLinearHom (complexPointEvaluationHom Y m)
      (Manifold.constHom ℂ (Fin m → ℂ) (ComplexPoint Y))
      (ComplexAnalytic.SchemeLFTℂ.algebraMap (schemeLFTOfOverComplex Y hLFT)) := by
  intro c
  letI : Y.left.Over (Spec (CommRingCat.of ℂ)) := ⟨Y.hom⟩
  have halgULift : ComplexAnalytic.SchemeLFTℂ.algebraMapULift
        (schemeLFTOfOverComplex Y hLFT) =
      ((Scheme.ΓSpecIso (CommRingCat.of (ULift.{0} ℂ))).inv ≫
        (schemeLFTOfOverComplex Y hLFT).obj.hom.appTop).hom := by
    have h := ΓSpecIso_inv_ΓSpec_adjunction_homEquiv
      ((ΓSpec.adjunction.homEquiv _ (Opposite.op (CommRingCat.of (ULift.{0} ℂ)))).symm
        (schemeLFTOfOverComplex Y hLFT).obj.hom).unop
    have hop : (((ΓSpec.adjunction.homEquiv (schemeLFTOfOverComplex Y hLFT).obj.left
          (Opposite.op (CommRingCat.of (ULift.{0} ℂ)))).symm
        (schemeLFTOfOverComplex Y hLFT).obj.hom).unop).op =
      (ΓSpec.adjunction.homEquiv (schemeLFTOfOverComplex Y hLFT).obj.left
        (Opposite.op (CommRingCat.of (ULift.{0} ℂ)))).symm
      (schemeLFTOfOverComplex Y hLFT).obj.hom :=
      Quiver.Hom.op_unop _
    have hhom := (congrArg (ΓSpec.adjunction.homEquiv _ (Opposite.op
        (CommRingCat.of (ULift.{0} ℂ)))) hop).trans (Equiv.apply_symm_apply _ _)
    have h2 := (congrArg (fun ψ => (Scheme.ΓSpecIso (CommRingCat.of (ULift.{0} ℂ))).inv ≫
      ψ.appTop) hhom).symm.trans h
    exact ((congrArg CommRingCat.Hom.hom h2).trans
      (congrArg (fun ψ => ψ.unop.hom)
        (ΓSpec.adjunction_homEquiv_symm_apply (schemeLFTOfOverComplex Y hLFT).obj.hom))).symm
  have hulift : CommRingCat.ofHom (ULift.ringEquiv : ULift.{0} ℂ ≃+* ℂ).toRingHom ≫
        (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv ≫ Y.hom.appTop =
      (Scheme.ΓSpecIso (CommRingCat.of (ULift.{0} ℂ))).inv ≫
        (schemeLFTOfOverComplex Y hLFT).obj.hom.appTop := by
    conv_rhs =>
      rw [schemeLFTOfOverComplex_hom, Scheme.Hom.comp_appTop]
      erw [← CategoryTheory.Category.assoc,
        ← Scheme.ΓSpecIso_inv_naturality, CategoryTheory.Category.assoc]
    rfl
  have hbase : AlgebraicGeometry.Scheme.Modules.baseRingToGlobalSections ℂ Y.left c =
      ComplexAnalytic.SchemeLFTℂ.algebraMap (schemeLFTOfOverComplex Y hLFT) c := by
    rw [AlgebraicGeometry.Scheme.Modules.baseRingToGlobalSections_apply,
      ComplexAnalytic.SchemeLFTℂ.algebraMap, RingHom.comp_apply, halgULift, ← hulift]
    rfl
  have hevalAlg : ∀ x : ComplexPoint Y,
      Point.evaluate (R := ℂ) ⊤
        (ComplexAnalytic.SchemeLFTℂ.algebraMap (schemeLFTOfOverComplex Y hLFT) c) x = c := by
    intro x
    have heval_id : ∀ s : Γ(Spec (CommRingCat.of ℂ), ⊤),
        Point.evaluate ⊤ s (𝟙 (Over.mk (𝟙 (Spec (CommRingCat.of ℂ))))) =
          (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom.hom s := by
      intro s
      have hx : Point.underlying (𝟙 (Over.mk (𝟙 (Spec (CommRingCat.of ℂ))))) ∈
          (⊤ : (Spec (CommRingCat.of ℂ)).Opens) := trivial
      rw [Point.evaluate, dite_eq_left hx]
      have hstalk : Point.stalkHom (𝟙 (Over.mk (𝟙 (Spec (CommRingCat.of ℂ))))) =
          Scheme.stalkClosedPointTo (Spec.map (𝟙 (CommRingCat.of ℂ))) := by
        show Scheme.stalkClosedPointTo (𝟙 (Spec (CommRingCat.of ℂ))) = _
        congr 1
        exact (AlgebraicGeometry.Spec.map_id _).symm
      have h := ConcreteCategory.congr_hom
        (Scheme.germ_stalkClosedPointTo_Spec
          (φ := 𝟙 (CommRingCat.of ℂ))) s
      rw [hstalk]
      exact h
    let fO : Y ⟶ Over.mk (𝟙 (Spec (CommRingCat.of ℂ))) :=
      Over.homMk Y.hom (by simp)
    have hmap : Point.map fO x =
        𝟙 (Over.mk (𝟙 (Spec (CommRingCat.of ℂ)))) := by
      ext
      exact x.w
    have hmem : Point.evaluate ⊤ ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv c)
          (Point.map fO x) = c := by
      rw [hmap, heval_id]
      simp
    have hevmap := Point.evaluate_map fO
      (⊤ : (Spec (CommRingCat.of ℂ)).Opens) ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv c) x
    simp only [Opens.map_top] at hevmap
    rw [← hbase, AlgebraicGeometry.Scheme.Modules.baseRingToGlobalSections_apply]
    exact hevmap.symm.trans hmem
  have hbconst : (complexPointEvaluationHom Y m).globalSectionsRingHom
        (ComplexAnalytic.SchemeLFTℂ.algebraMap (schemeLFTOfOverComplex Y hLFT) c) =
      Manifold.constHom ℂ (Fin m → ℂ) (ComplexPoint Y) c := by
    have hbRing := complexPointEvaluationHom_toRingSheafHom Y m
    dsimp only at hbRing
    have hsec : (complexPointEvaluationHom Y m).globalSectionsRingHom
          (ComplexAnalytic.SchemeLFTℂ.algebraMap (schemeLFTOfOverComplex Y hLFT) c) =
        (((pointwiseEvaluationRingSheafMorphism Y m (complexPointEvaluationHom Y m).base
            (complexPointEvaluationHom_base Y m).symm) ≫
          ((Opens.map (complexPointEvaluationHom Y m).base).sheafPushforwardContinuous
            RingCat (Opens.grothendieckTopology
              ↑Y.left.toLocallyRingedSpace.toPresheafedSpace)
            (Opens.grothendieckTopology
              ↑(complexPointLocallyRingedSpace Y m).toPresheafedSpace)).map
            ((sheafCompose _ (forget₂ CommRingCat RingCat)).mapIso
              (holomorphicStructureSheafHironakaIso (E := Fin m → ℂ)
                (ComplexPoint Y))).hom).hom.app (op ⊤))
          (ComplexAnalytic.SchemeLFTℂ.algebraMap (schemeLFTOfOverComplex Y hLFT) c) :=
      ConcreteCategory.congr_hom (congrArg (fun φ => φ.hom.app (op ⊤)) hbRing) _
    apply ContMDiffMap.ext
    intro z
    rw [hsec]
    show ((holomorphicStructureSheafHironakaIso (E := Fin m → ℂ)
        (ComplexPoint Y)).hom.hom.app
          (op (⊤ : Opens (ComplexPoint Y)))
          ((pointwiseEvaluationRingSheafMorphism Y m (complexPointEvaluationHom Y m).base
            (complexPointEvaluationHom_base Y m).symm).hom.app (op ⊤)
            (ComplexAnalytic.SchemeLFTℂ.algebraMap (schemeLFTOfOverComplex Y hLFT) c))) z =
      (Manifold.constHom ℂ (Fin m → ℂ) (ComplexPoint Y) c) z
    calc _ = TauCeti.holomorphicStructureSheaf.toFun 𝓘(ℂ, Fin m → ℂ) (ComplexPoint Y)
            (op (⊤ : Opens (ComplexPoint Y)))
            ((pointwiseEvaluationRingSheafMorphism Y m (complexPointEvaluationHom Y m).base
              (complexPointEvaluationHom_base Y m).symm).hom.app (op ⊤)
              (ComplexAnalytic.SchemeLFTℂ.algebraMap (schemeLFTOfOverComplex Y hLFT) c)) z :=
          holomorphicStructureSheafHironakaIso_hom_app_apply _ _ _ _
      _ = Point.evaluate (R := ℂ) ⊤
            (ComplexAnalytic.SchemeLFTℂ.algebraMap (schemeLFTOfOverComplex Y hLFT) c) z.1 := by
          have hsec_pt : ∀ (a : TopCat.of (ComplexPoint Y) ⟶ Y.left.toTopCat)
              (ha : TopCat.ofHom ⟨Point.underlying,
                ComplexPoint.continuous_underlying_to_zariski Y⟩ = a)
              (s : Γ(Y.left, ⊤)) (z : ↥(⊤ : Opens (ComplexPoint Y))),
              TauCeti.holomorphicStructureSheaf.toFun 𝓘(ℂ, Fin m → ℂ) (ComplexPoint Y)
                  (op ⊤)
                  ((pointwiseEvaluationRingSheafMorphism Y m a ha).hom.app (op ⊤) s) z =
                Point.evaluate (R := ℂ) ⊤ s z.1 := by
            intro a ha s z
            subst ha
            have happ : ((pointwiseEvaluationRingSheafMorphism Y m
                  (TopCat.ofHom ⟨Point.underlying,
                    ComplexPoint.continuous_underlying_to_zariski Y⟩) rfl).hom.app
                    (op ⊤)) s =
                (((sheafCompose _ (forget₂ CommRingCat RingCat)).map
                  (pointwiseEvaluationSheafMorphism Y m)).hom.app (op ⊤)) s := by
              exact ConcreteCategory.congr_hom
                (congrArg (fun φ : (sheafCompose (Opens.grothendieckTopology Y.left)
                    (forget₂ CommRingCat RingCat)).obj Y.left.sheaf ⟶
                  (TopCat.Sheaf.pushforward RingCat
                    (TopCat.ofHom ⟨Point.underlying,
                      ComplexPoint.continuous_underlying_to_zariski Y⟩)).obj
                    ((sheafCompose _ (forget₂ CommRingCat RingCat)).obj
                      (TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin m → ℂ)
                        (ComplexPoint Y))) => φ.hom.app (op ⊤))
                  (pointwiseEvaluationRingSheafMorphism_eq_map Y m)) s
            calc TauCeti.holomorphicStructureSheaf.toFun 𝓘(ℂ, Fin m → ℂ) (ComplexPoint Y)
                    (op ⊤)
                    ((pointwiseEvaluationRingSheafMorphism Y m
                      (TopCat.ofHom ⟨Point.underlying,
                        ComplexPoint.continuous_underlying_to_zariski Y⟩) rfl).hom.app
                        (op ⊤) s) z =
                TauCeti.holomorphicStructureSheaf.toFun 𝓘(ℂ, Fin m → ℂ) (ComplexPoint Y)
                    (op ⊤)
                    (((sheafCompose _ (forget₂ CommRingCat RingCat)).map
                      (pointwiseEvaluationSheafMorphism Y m)).hom.app (op ⊤) s) z :=
                  congrArg (fun t => TauCeti.holomorphicStructureSheaf.toFun
                    𝓘(ℂ, Fin m → ℂ) (ComplexPoint Y) (op ⊤) t z) happ
              _ = Point.evaluate (R := ℂ) ⊤ s z.1 :=
                  pointwiseEvaluationSheafMorphism_apply Y m ⊤ s z.1 trivial
          exact hsec_pt _ _ _ z
      _ = c := hevalAlg z.1
      _ = _ := rfl
  exact hbconst

end HodgeAtoms

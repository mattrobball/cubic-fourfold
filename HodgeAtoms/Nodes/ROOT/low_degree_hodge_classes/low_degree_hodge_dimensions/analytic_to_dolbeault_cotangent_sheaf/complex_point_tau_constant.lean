module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.low_degree_hodge_dimensions.coherent_dolbeault_comparison.scheme_lft_of_over_complex
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.canonical_section.gaga_global_sections.complex_point_evaluation_hom
public import HodgeAtoms.Nodes.«def».holomorphic_structure_sheaf_hironaka_iso
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.Manifold
public import Oka.Analytification.GAGA.CohomologyComparisonLinear
public import Oka.Analytification.GAGA.SheafAnalytification
public import TauCeti.AlgebraicGeometry.Modules.GlobalSections
import HodgeAtoms.Nodes.«def».holomorphic_structure_sheaf_hironaka_iso.api
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.low_degree_hodge_dimensions.coherent_dolbeault_comparison.scheme_lft_of_over_complex.api

public section

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open scoped Manifold ContDiff

namespace HodgeAtoms

/-- The constant `c` is the same global function on complex points whether it comes from the
base ring of the scheme, from `algebraMap ℂ` for Tau Ceti's holomorphic structure sheaf carried
along `holomorphicStructureSheafHironakaIso`, or from the analytification along an
identification `i` compatible with evaluation and analytification. -/
theorem complexPointTauConstant
    (X : Over (Spec (CommRingCat.of ℂ))) (d : ℕ) [SmoothOfRelativeDimension d X.hom]
    [IsManifold 𝓘(ℂ, Fin d → ℂ) ω (ComplexPoint X)]
    (hLFT : LocallyOfFiniteType X.hom)
    (i : (ComplexAnalytic.analytification.obj
      (schemeLFTOfOverComplex X hLFT)).toLocallyRingedSpace ≅
        complexPointLocallyRingedSpace X d)
    (hi : i.hom ≫ complexPointEvaluationHom X d =
      ComplexAnalytic.analytificationπLRS (schemeLFTOfOverComplex X hLFT))
    (c : ℂ) :
    (∀ x : ComplexPoint X,
      Point.evaluate (R := ℂ) ⊤
        (ComplexAnalytic.SchemeLFTℂ.algebraMap (schemeLFTOfOverComplex X hLFT) c) x = c) ∧
    ((complexPointEvaluationHom X d).globalSectionsRingHom
      (ComplexAnalytic.SchemeLFTℂ.algebraMap (schemeLFTOfOverComplex X hLFT) c) =
        Manifold.constHom ℂ (Fin d → ℂ) (ComplexPoint X) c) ∧
    (((sheafCompose (Opens.grothendieckTopology
        ↑(complexPointLocallyRingedSpace X d).toPresheafedSpace)
        (forget₂ CommRingCat RingCat)).mapIso
        (holomorphicStructureSheafHironakaIso (E := Fin d → ℂ) (ComplexPoint X))).hom.hom.app
          (op ⊤)
          (algebraMap ℂ
            ((TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin d → ℂ) (ComplexPoint X)).obj.obj
              (op ⊤)) c) =
        Manifold.constHom ℂ (Fin d → ℂ) (ComplexPoint X) c) ∧
    (((sheafCompose (Opens.grothendieckTopology
        ↑(complexPointLocallyRingedSpace X d).toPresheafedSpace)
        (forget₂ CommRingCat RingCat)).mapIso
        (holomorphicStructureSheafHironakaIso (E := Fin d → ℂ) (ComplexPoint X))).hom.hom.app
          (op ⊤)
          (algebraMap ℂ
            ((TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin d → ℂ) (ComplexPoint X)).obj.obj
              (op ⊤)) c) =
      i.inv.globalSectionsRingHom
        ((ComplexAnalytic.analytification.obj
          (schemeLFTOfOverComplex X hLFT)).algebraMap c)) := by
  letI : X.left.Over (Spec (CommRingCat.of ℂ)) := ⟨X.hom⟩
  have halgULift : ComplexAnalytic.SchemeLFTℂ.algebraMapULift
        (schemeLFTOfOverComplex X hLFT) =
      ((Scheme.ΓSpecIso (CommRingCat.of (ULift.{0} ℂ))).inv ≫
        (schemeLFTOfOverComplex X hLFT).obj.hom.appTop).hom := by
    have h := ΓSpecIso_inv_ΓSpec_adjunction_homEquiv
      ((ΓSpec.adjunction.homEquiv _ (Opposite.op (CommRingCat.of (ULift.{0} ℂ)))).symm
        (schemeLFTOfOverComplex X hLFT).obj.hom).unop
    have hop : (((ΓSpec.adjunction.homEquiv (schemeLFTOfOverComplex X hLFT).obj.left
          (Opposite.op (CommRingCat.of (ULift.{0} ℂ)))).symm
        (schemeLFTOfOverComplex X hLFT).obj.hom).unop).op =
      (ΓSpec.adjunction.homEquiv (schemeLFTOfOverComplex X hLFT).obj.left
        (Opposite.op (CommRingCat.of (ULift.{0} ℂ)))).symm
      (schemeLFTOfOverComplex X hLFT).obj.hom :=
      Quiver.Hom.op_unop _
    have hhom := (congrArg (ΓSpec.adjunction.homEquiv _ (Opposite.op
        (CommRingCat.of (ULift.{0} ℂ)))) hop).trans (Equiv.apply_symm_apply _ _)
    have h2 := (congrArg (fun ψ => (Scheme.ΓSpecIso (CommRingCat.of (ULift.{0} ℂ))).inv ≫
      ψ.appTop) hhom).symm.trans h
    exact ((congrArg CommRingCat.Hom.hom h2).trans
      (congrArg (fun ψ => ψ.unop.hom)
        (ΓSpec.adjunction_homEquiv_symm_apply (schemeLFTOfOverComplex X hLFT).obj.hom))).symm
  have hulift : CommRingCat.ofHom (ULift.ringEquiv : ULift.{0} ℂ ≃+* ℂ).toRingHom ≫
        (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv ≫ X.hom.appTop =
      (Scheme.ΓSpecIso (CommRingCat.of (ULift.{0} ℂ))).inv ≫
        (schemeLFTOfOverComplex X hLFT).obj.hom.appTop := by
    conv_rhs =>
      rw [schemeLFTOfOverComplex_hom, Scheme.Hom.comp_appTop]
      erw [← CategoryTheory.Category.assoc,
        ← Scheme.ΓSpecIso_inv_naturality, CategoryTheory.Category.assoc]
    rfl
  have hbase : AlgebraicGeometry.Scheme.Modules.baseRingToGlobalSections ℂ X.left c =
      ComplexAnalytic.SchemeLFTℂ.algebraMap (schemeLFTOfOverComplex X hLFT) c := by
    rw [AlgebraicGeometry.Scheme.Modules.baseRingToGlobalSections_apply,
      ComplexAnalytic.SchemeLFTℂ.algebraMap, RingHom.comp_apply, halgULift, ← hulift]
    rfl
  have hevalAlg : ∀ x : ComplexPoint X,
      Point.evaluate (R := ℂ) ⊤
        (ComplexAnalytic.SchemeLFTℂ.algebraMap (schemeLFTOfOverComplex X hLFT) c) x = c := by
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
    let fO : X ⟶ Over.mk (𝟙 (Spec (CommRingCat.of ℂ))) :=
      Over.homMk X.hom (by simp)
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
  have hbconst : (complexPointEvaluationHom X d).globalSectionsRingHom
        (ComplexAnalytic.SchemeLFTℂ.algebraMap (schemeLFTOfOverComplex X hLFT) c) =
      Manifold.constHom ℂ (Fin d → ℂ) (ComplexPoint X) c := by
    have hbRing := complexPointEvaluationHom_toRingSheafHom X d
    dsimp only at hbRing
    have hsec : (complexPointEvaluationHom X d).globalSectionsRingHom
          (ComplexAnalytic.SchemeLFTℂ.algebraMap (schemeLFTOfOverComplex X hLFT) c) =
        (((pointwiseEvaluationRingSheafMorphism X d (complexPointEvaluationHom X d).base
            (complexPointEvaluationHom_base X d).symm) ≫
          ((Opens.map (complexPointEvaluationHom X d).base).sheafPushforwardContinuous
            RingCat (Opens.grothendieckTopology
              ↑X.left.toLocallyRingedSpace.toPresheafedSpace)
            (Opens.grothendieckTopology
              ↑(complexPointLocallyRingedSpace X d).toPresheafedSpace)).map
            ((sheafCompose _ (forget₂ CommRingCat RingCat)).mapIso
              (holomorphicStructureSheafHironakaIso (E := Fin d → ℂ)
                (ComplexPoint X))).hom).hom.app (op ⊤))
          (ComplexAnalytic.SchemeLFTℂ.algebraMap (schemeLFTOfOverComplex X hLFT) c) :=
      ConcreteCategory.congr_hom (congrArg (fun φ => φ.hom.app (op ⊤)) hbRing) _
    apply ContMDiffMap.ext
    intro z
    rw [hsec]
    show ((holomorphicStructureSheafHironakaIso (E := Fin d → ℂ)
        (ComplexPoint X)).hom.hom.app
          (op (⊤ : Opens (ComplexPoint X)))
          ((pointwiseEvaluationRingSheafMorphism X d (complexPointEvaluationHom X d).base
            (complexPointEvaluationHom_base X d).symm).hom.app (op ⊤)
            (ComplexAnalytic.SchemeLFTℂ.algebraMap (schemeLFTOfOverComplex X hLFT) c))) z =
      (Manifold.constHom ℂ (Fin d → ℂ) (ComplexPoint X) c) z
    calc _ = TauCeti.holomorphicStructureSheaf.toFun 𝓘(ℂ, Fin d → ℂ) (ComplexPoint X)
            (op (⊤ : Opens (ComplexPoint X)))
            ((pointwiseEvaluationRingSheafMorphism X d (complexPointEvaluationHom X d).base
              (complexPointEvaluationHom_base X d).symm).hom.app (op ⊤)
              (ComplexAnalytic.SchemeLFTℂ.algebraMap (schemeLFTOfOverComplex X hLFT) c)) z :=
          holomorphicStructureSheafHironakaIso_hom_app_apply _ _ _ _
      _ = Point.evaluate (R := ℂ) ⊤
            (ComplexAnalytic.SchemeLFTℂ.algebraMap (schemeLFTOfOverComplex X hLFT) c) z.1 := by
          have hsec_pt : ∀ (a : TopCat.of (ComplexPoint X) ⟶ X.left.toTopCat)
              (ha : TopCat.ofHom ⟨Point.underlying,
                ComplexPoint.continuous_underlying_to_zariski X⟩ = a)
              (s : Γ(X.left, ⊤)) (z : ↥(⊤ : Opens (ComplexPoint X))),
              TauCeti.holomorphicStructureSheaf.toFun 𝓘(ℂ, Fin d → ℂ) (ComplexPoint X)
                  (op ⊤)
                  ((pointwiseEvaluationRingSheafMorphism X d a ha).hom.app (op ⊤) s) z =
                Point.evaluate (R := ℂ) ⊤ s z.1 := by
            intro a ha s z
            subst ha
            have happ : ((pointwiseEvaluationRingSheafMorphism X d
                  (TopCat.ofHom ⟨Point.underlying,
                    ComplexPoint.continuous_underlying_to_zariski X⟩) rfl).hom.app
                    (op ⊤)) s =
                (((sheafCompose _ (forget₂ CommRingCat RingCat)).map
                  (pointwiseEvaluationSheafMorphism X d)).hom.app (op ⊤)) s := by
              exact ConcreteCategory.congr_hom
                (congrArg (fun φ : (sheafCompose (Opens.grothendieckTopology X.left)
                    (forget₂ CommRingCat RingCat)).obj X.left.sheaf ⟶
                  (TopCat.Sheaf.pushforward RingCat
                    (TopCat.ofHom ⟨Point.underlying,
                      ComplexPoint.continuous_underlying_to_zariski X⟩)).obj
                    ((sheafCompose _ (forget₂ CommRingCat RingCat)).obj
                      (TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin d → ℂ)
                        (ComplexPoint X))) => φ.hom.app (op ⊤))
                  (pointwiseEvaluationRingSheafMorphism_eq_map X d)) s
            calc TauCeti.holomorphicStructureSheaf.toFun 𝓘(ℂ, Fin d → ℂ) (ComplexPoint X)
                    (op ⊤)
                    ((pointwiseEvaluationRingSheafMorphism X d
                      (TopCat.ofHom ⟨Point.underlying,
                        ComplexPoint.continuous_underlying_to_zariski X⟩) rfl).hom.app
                        (op ⊤) s) z =
                TauCeti.holomorphicStructureSheaf.toFun 𝓘(ℂ, Fin d → ℂ) (ComplexPoint X)
                    (op ⊤)
                    (((sheafCompose _ (forget₂ CommRingCat RingCat)).map
                      (pointwiseEvaluationSheafMorphism X d)).hom.app (op ⊤) s) z :=
                  congrArg (fun t => TauCeti.holomorphicStructureSheaf.toFun
                    𝓘(ℂ, Fin d → ℂ) (ComplexPoint X) (op ⊤) t z) happ
              _ = Point.evaluate (R := ℂ) ⊤ s z.1 :=
                  pointwiseEvaluationSheafMorphism_apply X d ⊤ s z.1 trivial
          exact hsec_pt _ _ _ z
      _ = c := hevalAlg z.1
      _ = _ := rfl
  have hτTau : (((sheafCompose (Opens.grothendieckTopology
          ↑(complexPointLocallyRingedSpace X d).toPresheafedSpace)
          (forget₂ CommRingCat RingCat)).mapIso
          (holomorphicStructureSheafHironakaIso (E := Fin d → ℂ) (ComplexPoint X))).hom.hom.app
            (op ⊤)
            (algebraMap ℂ
              ((TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin d → ℂ) (ComplexPoint X)).obj.obj
                (op ⊤)) c) =
        Manifold.constHom ℂ (Fin d → ℂ) (ComplexPoint X) c) := by
    apply ContMDiffMap.ext
    intro z
    show ((holomorphicStructureSheafHironakaIso (E := Fin d → ℂ)
        (ComplexPoint X)).hom.hom.app (op ⊤)
          (algebraMap ℂ
            ((TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin d → ℂ) (ComplexPoint X)).obj.obj
              (op ⊤)) c)) z =
      (Manifold.constHom ℂ (Fin d → ℂ) (ComplexPoint X) c) z
    calc _ = TauCeti.holomorphicStructureSheaf.toFun 𝓘(ℂ, Fin d → ℂ) (ComplexPoint X) (op ⊤)
            (algebraMap ℂ
              ((TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin d → ℂ) (ComplexPoint X)).obj.obj
                (op ⊤)) c) z :=
          holomorphicStructureSheafHironakaIso_hom_app_apply _ _ _ _
      _ = c := TauCeti.holomorphicStructureSheaf.algebraMap_apply _ _ _
      _ = _ := rfl
  have hτconst : (((sheafCompose (Opens.grothendieckTopology
          ↑(complexPointLocallyRingedSpace X d).toPresheafedSpace)
          (forget₂ CommRingCat RingCat)).mapIso
          (holomorphicStructureSheafHironakaIso (E := Fin d → ℂ) (ComplexPoint X))).hom.hom.app
            (op ⊤)
            (algebraMap ℂ
              ((TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin d → ℂ) (ComplexPoint X)).obj.obj
                (op ⊤)) c) =
        i.inv.globalSectionsRingHom
          ((ComplexAnalytic.analytification.obj
            (schemeLFTOfOverComplex X hLFT)).algebraMap c)) := by
    have hΓcomp : ∀ {Y Z W : LocallyRingedSpace} (f : Y ⟶ Z) (g : Z ⟶ W)
        (t : W.presheaf.obj (op ⊤)),
        f.globalSectionsRingHom (g.globalSectionsRingHom t) =
          (f ≫ g).globalSectionsRingHom t := by
      intro Y Z W f g t
      have hhom : (f ≫ g).globalSectionsRingHom =
          f.globalSectionsRingHom.comp g.globalSectionsRingHom := by
        simp only [LocallyRingedSpace.Hom.globalSectionsRingHom, op_comp, Functor.map_comp]
        rfl
      exact (DFunLike.congr_fun hhom t).symm
    rw [hτTau]
    have hπ : (ComplexAnalytic.analytification.obj
          (schemeLFTOfOverComplex X hLFT)).algebraMap c =
        i.hom.globalSectionsRingHom
          (Manifold.constHom ℂ (Fin d → ℂ) (ComplexPoint X) c) := by
      calc (ComplexAnalytic.analytification.obj
            (schemeLFTOfOverComplex X hLFT)).algebraMap c =
          (ComplexAnalytic.analytificationπLRS
            (schemeLFTOfOverComplex X hLFT)).globalSectionsRingHom
            (ComplexAnalytic.SchemeLFTℂ.algebraMap (schemeLFTOfOverComplex X hLFT) c) :=
          (ComplexAnalytic.isCLinearHom_analytificationπLRS c).symm
        _ = i.hom.globalSectionsRingHom
            ((complexPointEvaluationHom X d).globalSectionsRingHom
              (ComplexAnalytic.SchemeLFTℂ.algebraMap
                (schemeLFTOfOverComplex X hLFT) c)) := by
            rw [← hi]
            exact (hΓcomp i.hom (complexPointEvaluationHom X d) _).symm
        _ = i.hom.globalSectionsRingHom
            (Manifold.constHom ℂ (Fin d → ℂ) (ComplexPoint X) c) :=
          congrArg _ hbconst
    have hId : (i.inv ≫ i.hom).globalSectionsRingHom
          (Manifold.constHom ℂ (Fin d → ℂ) (ComplexPoint X) c) =
        (Manifold.constHom ℂ (Fin d → ℂ) (ComplexPoint X) c) := by
      rw [Iso.inv_hom_id]
      simp only [LocallyRingedSpace.Hom.globalSectionsRingHom]
      rfl
    rw [hπ]
    exact hId.symm.trans (hΓcomp i.inv i.hom _).symm
  exact ⟨hevalAlg, hbconst, hτTau, hτconst⟩

end HodgeAtoms

module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.low_degree_hodge_dimensions.coherent_dolbeault_comparison.scheme_lft_of_over_complex
public import Oka.Analytification.GAGA.SheafAnalytification
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.canonical_section.gaga_global_sections.complex_point_locally_ringed_space
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.canonical_section.gaga_global_sections.complex_point_evaluation_hom


import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.canonical_section.holomorphic_form_algebraic.smooth_analytification_modules_on_complex_points.comparison_morphism
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.canonical_section.holomorphic_form_algebraic.smooth_analytification_modules_on_complex_points.stalk_injective
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.canonical_section.holomorphic_form_algebraic.smooth_analytification_modules_on_complex_points.stalk_surjective
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.canonical_section.holomorphic_form_algebraic.smooth_analytification_modules_on_complex_points.evaluation_pullback
import Mathlib.Geometry.RingedSpace.OpenImmersion
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.functorial_line_bundle_analytification.carrier_public.analytificationOfModule

public section

open AlgebraicGeometry CategoryTheory TopologicalSpace

namespace HodgeAtoms

/-- The comparison morphism from the complex-point space to Oka's analytification is an
isomorphism of locally ringed spaces over the scheme, with underlying map given by the
complex-point homeomorphism. -/
theorem smoothComplexPointComparisonIso
    (Y : Over (Spec (CommRingCat.of ℂ))) (m : ℕ) [SmoothOfRelativeDimension m Y.hom]
    (hLFT : LocallyOfFiniteType Y.hom) :
    let T := schemeLFTOfOverComplex Y hLFT
    ∀ (e : (ComplexAnalytic.analytification.obj T).toLocallyRingedSpace.toTopCat ≃ₜ ComplexPoint Y),
      (∀ x, (ComplexAnalytic.analytificationπLRS T).base x = (e x).underlying) →
      ∃ i : (ComplexAnalytic.analytification.obj T).toLocallyRingedSpace ≅
          complexPointLocallyRingedSpace Y m,
        i.hom ≫ complexPointEvaluationHom Y m = ComplexAnalytic.analytificationπLRS T ∧
        i.hom.base = (TopCat.isoOfHomeo e).hom := by
  dsimp only
  intro e he
  let T := schemeLFTOfOverComplex Y hLFT
  let a : (ComplexAnalytic.analytification.obj T).toLocallyRingedSpace ⟶
      Y.left.toLocallyRingedSpace := ComplexAnalytic.analytificationπLRS T
  let b := complexPointEvaluationHom Y m
  obtain ⟨q, hq, hqa⟩ := smoothComplexPointComparisonMorphism Y m hLFT e he
  have (z : (complexPointLocallyRingedSpace Y m).toSheafedSpace) :
      IsIso (q.stalkMap z) :=
    (ConcreteCategory.isIso_iff_bijective _).2
      ⟨smoothComplexPointComparisonStalkInjective Y m hLFT e q hq hqa z,
        smoothComplexPointComparisonStalkSurjective Y m hLFT e q hq hqa z⟩
  have : LocallyRingedSpace.IsOpenImmersion q :=
    LocallyRingedSpace.IsOpenImmersion.of_stalk_iso q
      (hq.symm ▸ e.symm.isOpenEmbedding)
  have : Epi q.base := by
    rw [hq]
    infer_instance
  have : IsIso q := LocallyRingedSpace.IsOpenImmersion.to_iso q
  refine ⟨(asIso q).symm, ?_, ?_⟩
  · have hqa' : q ≫ a = b := hqa
    calc
      inv q ≫ b = inv q ≫ q ≫ a := congrArg (inv q ≫ ·) hqa'.symm
      _ = a := IsIso.inv_hom_id_assoc q a
  · have ht : LocallyRingedSpace.forgetToTop.mapIso (asIso q) =
        (TopCat.isoOfHomeo e).symm := Iso.ext hq
    exact congrArg Iso.inv ht

/-- On a smooth complex scheme, transporting the analytified module sheaf through the
point identification over the scheme gives the module analytified by regular evaluation.
The comparison is an isomorphism of the underlying sheaves of abelian groups. -/
@[blueprint "smooth_analytification_modules_on_complex_points"]
theorem smoothAnalytificationModulesOnComplexPoints
    (Y : Over (Spec (CommRingCat.of ℂ))) (m : ℕ) [SmoothOfRelativeDimension m Y.hom]
    (hLFT : LocallyOfFiniteType Y.hom) :
    let T := schemeLFTOfOverComplex Y hLFT
    ∀ (e : (ComplexAnalytic.analytification.obj T).toLocallyRingedSpace.toTopCat ≃ₜ ComplexPoint Y),
      (∀ x, (ComplexAnalytic.analytificationπLRS T).base x = (e x).underlying) →
      ∀ F : Y.left.Modules,
        Nonempty (((TopCat.Sheaf.pushforward AddCommGrpCat (TopCat.isoOfHomeo e).hom).obj
          ((SheafOfModules.toSheaf _).obj ((ComplexAnalytic.analytificationModules T).obj F))) ≅
            (SheafOfModules.toSheaf _).obj (analytificationOfModule Y m F)) := by
  dsimp only
  intro e he F
  let T := schemeLFTOfOverComplex Y hLFT
  let a : (ComplexAnalytic.analytification.obj T).toLocallyRingedSpace ⟶
      Y.left.toLocallyRingedSpace := ComplexAnalytic.analytificationπLRS T
  let b := complexPointEvaluationHom Y m
  obtain ⟨i, hi, hbase⟩ := smoothComplexPointComparisonIso Y m hLFT e he
  have hi : i.hom ≫ b = a := hi
  have hbase : i.hom.base = (TopCat.isoOfHomeo e).hom := hbase
  have hPullback : Nonempty
      (((TopCat.Sheaf.pushforward AddCommGrpCat (TopCat.isoOfHomeo e).hom).obj
        ((SheafOfModules.toSheaf _).obj ((ComplexAnalytic.analytificationModules T).obj F))) ≅
        (SheafOfModules.toSheaf _).obj (b.pullbackModules.obj F)) := by
    have idPull (X : LocallyRingedSpace.{0}) :
        (𝟙 X : X ⟶ X).pullbackModules ≅ 𝟭 _ := by
      exact SheafOfModules.pullbackId X.ringSheaf
    let eqv := CategoryTheory.Equivalence.mk i.hom.pullbackModules i.inv.pullbackModules
      (LocallyRingedSpace.Hom.pullbackModulesComp i.inv i.hom ≪≫
        LocallyRingedSpace.Hom.pullbackModulesCongr i.inv_hom_id ≪≫ idPull _).symm
      (LocallyRingedSpace.Hom.pullbackModulesComp i.hom i.inv ≪≫
        LocallyRingedSpace.Hom.pullbackModulesCongr i.hom_inv_id ≪≫ idPull _)
    have h := i.hom.pullbackModulesAdj.rightAdjointUniq eqv.toAdjunction
    have hcomp : i.inv ≫ a = b := by rw [← hi, Iso.inv_hom_id_assoc]
    have hm := (LocallyRingedSpace.Hom.pullbackModulesComp i.inv a ≪≫
      LocallyRingedSpace.Hom.pullbackModulesCongr hcomp).app F
    have hiso := (SheafOfModules.toSheaf _).mapIso
      (h.app (a.pullbackModules.obj F) ≪≫ hm)
    rw [← hbase]
    exact ⟨hiso⟩
  obtain ⟨h⟩ := hPullback
  obtain ⟨hEvaluation⟩ := complexPointEvaluationPullbackAbelianIso Y m F
  exact ⟨h ≪≫ hEvaluation⟩

end HodgeAtoms

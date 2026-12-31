module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model_public.NormalSheafChartChange
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.conormal_square_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.conormal_differential_on_smooth_charts
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.induced_cotangent_transition
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.ambient_map_difference_homotopy.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_geometry.conormal_square_commutes
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.conormal_differential_choose_law

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.coefficient.arrow
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.coefficient.api

public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Limits MonoidalCategory Bicategory
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Pseudofunctor.StrongTrans MonObj CartesianMonoidalCategory

namespace HodgeAtoms.Stack
attribute [local instance] HasDerivedCategory.standard
set_option cleanup.letToHave false in
set_option backward.isDefEq.respectTransparency false in
/-- For one chart change, the conormal arrow map on quotient cohomology sheaves with its two component identities -/
theorem cotangentNormalCoefficientSquare {X S : StackInGroupoids.{0}}
    (hS : IsAlgebraicStack S) (p : StackInGroupoids.Hom X S)
    (a : SmoothAtlas S.toSchPseudofunctor) :
    let schemeMap {V W : Scheme.{0}} (f : V ⟶ W) :
        (schemeStack V).toSchPseudofunctor ⟶ (schemeStack W).toSchPseudofunctor :=
      HodgeAtoms.schemeStackMap f
    let schemeMapComp {V W Y : Scheme.{0}} (f : V ⟶ W) (g : W ⟶ Y) :
        schemeMap (f ≫ g) ≅ schemeMap f ≫ schemeMap g :=
      eqToIso (congrArg (HodgeAtoms.Stack.ofPresheafHom)
        (yoneda.map_comp f g)) ≪≫
      CategoryTheory.Pseudofunctor.ofPresheafMapComp (yoneda.map f) (yoneda.map g)
    let Chart := RelativeConeEmbeddingChart p
    let hP (chart : Chart) : IsDeligneMumford (schemeStack chart.P) :=
      algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj chart.P)
    let hr (chart : Chart) : IsRepresentableWith (fun _ _ _ => True) chart.toTarget := by
      refine ⟨chart.smooth.1, chart.smooth.2.1, ?_⟩
      intro T t
      obtain ⟨V, _⟩ := chart.smooth.2.2 T t
      exact ⟨V, trivial⟩
    let RP (chart : Chart) :=
      ringCatSheaf (structureSheafCommRing (schemeStack chart.P).toSchPseudofunctor)
    let locP (chart : Chart) : HasDerivedCategory.{1} (SheafOfModules.{1} (RP chart)) :=
      letI := derivedSheafLocallySmall (RP chart)
      MorphismProperty.hasLocalizationOfLocallySmall
        (HomologicalComplex.quasiIso _ (ComplexShape.up ℤ))
        (@DerivedCategory.Q _ _ _ (HasDerivedCategory.standard (SheafOfModules.{1} (RP chart))))
    let omegaModel (chart : Chart) :=
      @smoothSchemeCotangentDegreeZero S hS chart.P chart.toTarget (hP chart) chart.smooth
        (hr chart) a (locP chart)
    let Ω (chart : Chart) := (omegaModel chart).choose
    let M (chart : Chart) := (@Scheme.Hom.conormal _ _ chart.i (@IsImmersion.instOfIsClosedImmersion _ _ _ chart.isClosedImmersion)).obj
    let G (chart : Chart) := (Scheme.Modules.pullback chart.i).obj (Ω chart)
    let d (chart : Chart) :=
      (@conormalDifferentialOnSmoothCharts S hS chart.P chart.U chart.toTarget (hP chart)
        chart.smooth (hr chart) a (locP chart) chart.i chart.isClosedImmersion
        (Ω chart) (omegaModel chart).choose_spec.2.some).choose
    (hM : ∀ chart : Chart, (M chart).IsQuasicoherent) →
    (hGqc : ∀ chart : Chart, (G chart).IsQuasicoherent) →
    let dQC (chart : Chart) : (⟨M chart, hM chart⟩ : QuasicoherentSheaf chart.U) ⟶
        ⟨G chart, hGqc chart⟩ := ⟨d chart⟩
    let Change := NormalSheafChartChange p schemeMapComp
    ∀ (chart chart' : Chart) (change : Change chart' chart),
    let h := change.ambient.chartMap
    letI := change.ambient.chartEtale
    let b := change.ambient.ambientMap
    letI := change.ambient.ambientSmooth
    let overS := change.ambient.overTarget
    let sq := change.ambient.commutingSquare
    let dM := @conormalSquareMap _ _ _ _ chart.i chart'.i h b
      chart.isClosedImmersion chart'.isClosedImmersion sq
    let pullQC := QuasicoherentSheaf.pullback h
    let c := QuasicoherentSheaf.pullbackCompιIso h
    let E : QuasicoherentSheaf chart.U := ⟨M chart, hM chart⟩
    let H : QuasicoherentSheaf chart.U := ⟨G chart, hGqc chart⟩
    ∃ dG : (Scheme.Modules.pullback h).obj (G chart) ⟶ G chart',
    IsInducedCotangentTransition hS a chart.i chart'.i h b chart.toTarget chart'.toTarget
      chart.smooth chart'.smooth overS sq (G chart) (G chart') dG ∧
    ∃ onQC : pullQC.mapArrow.obj (Arrow.mk (dQC chart)) ⟶ Arrow.mk (dQC chart'),
    onQC.left.hom = c.hom.app E ≫ dM ∧
    onQC.right.hom = c.hom.app H ≫ dG := by
  intro schemeMap schemeMapComp Chart hP hr RP locP omegaModel Ω M G d
    hM hGqc dQC Change chart chart' change h b overS sq dM pullQC c E H
  have hh : Etale h := change.ambient.chartEtale
  have hb : Smooth b := change.ambient.ambientSmooth
  let presentation (chart : Chart) :=
    RelativeDmCotangentPresentation.ofSmoothAtlas (f := chart.toTarget) (hP chart) hS a
  let cotangentMap := (@RelativeDmCotangentDescent (schemeStack chart.P) S
    (schemeStack chart'.P) S (hP chart) (hP chart') hS hS chart.toTarget chart'.toTarget
    (schemeStackMap b) (𝟙 S.toSchPseudofunctor)
    (overS ≪≫ (Bicategory.rightUnitor (B := SchPseudofunctor.{0}) chart'.toTarget).symm)
    (presentation chart) (presentation chart') (locP chart) (locP chart')).val
  obtain ⟨dΩ, hdΩ, cond⟩ := @FlatSchemeDegreeZeroMapCondition.chosen chart.P chart'.P b
    (inferInstance : AlgebraicGeometry.Flat b) (locP chart) (locP chart') 
        (@RelativeDmCotangentPresentation.cotangentObject (schemeStack chart.P) S chart.toTarget (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj chart.P)) hS (RelativeDmCotangentPresentation.ofSmoothAtlas (X := schemeStack chart.P) (S := S) (f := chart.toTarget) (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj chart.P)) hS a) (locP chart)) (@RelativeDmCotangentPresentation.cotangentObject (schemeStack chart'.P) S chart'.toTarget (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj chart'.P)) hS (RelativeDmCotangentPresentation.ofSmoothAtlas (X := schemeStack chart'.P) (S := S) (f := chart'.toTarget) (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj chart'.P)) hS a) (locP chart'))
    (Ω chart) (Ω chart') (omegaModel chart).choose_spec.2.some
    (omegaModel chart').choose_spec.2.some cotangentMap
  let dG := (Scheme.Modules.pullbackComp h chart.i).hom.app (Ω chart) ≫
    (Scheme.Modules.pullbackCongr sq.symm).hom.app (Ω chart) ≫
    (Scheme.Modules.pullbackComp chart'.i b).inv.app (Ω chart) ≫
    (Scheme.Modules.pullback chart'.i).map dΩ
  refine ⟨dG, ?_, ?_⟩
  · constructor
    refine ⟨dΩ, cond, rfl, rfl, ?_⟩
    simp only [eqToHom_refl, Category.comp_id, pullbackAmbientDifferential_eq]
    erw [(Scheme.Modules.pullback h).map_id (G chart), Category.id_comp]
  · refine @cotangentNormalCoefficientArrow S hS chart.P chart'.P chart.U chart'.U
      chart.toTarget chart'.toTarget chart.smooth chart'.smooth chart.i chart'.i h b
      chart.isClosedImmersion chart'.isClosedImmersion hh hb overS sq a (locP chart) (locP chart')
      (Ω chart) (Ω chart') (omegaModel chart).choose_spec.1 (omegaModel chart').choose_spec.1
      (omegaModel chart).choose_spec.2.some (omegaModel chart').choose_spec.2.some
      (d chart) (d chart')
      (@isSmoothChartConormalDifferential_choose S hS chart.P chart.U chart.toTarget (hP chart)
        chart.smooth (hr chart) a (locP chart) chart.i chart.isClosedImmersion
        (Ω chart) (omegaModel chart).choose_spec.2.some)
      (@isSmoothChartConormalDifferential_choose S hS chart'.P chart'.U chart'.toTarget (hP chart')
        chart'.smooth (hr chart') a (locP chart') chart'.i chart'.isClosedImmersion
        (Ω chart') (omegaModel chart').choose_spec.2.some)
      cotangentMap (Eq.refl cotangentMap) dΩ ?_ (hM chart) (hM chart') (hGqc chart) (hGqc chart')
    exact hdΩ

end HodgeAtoms.Stack

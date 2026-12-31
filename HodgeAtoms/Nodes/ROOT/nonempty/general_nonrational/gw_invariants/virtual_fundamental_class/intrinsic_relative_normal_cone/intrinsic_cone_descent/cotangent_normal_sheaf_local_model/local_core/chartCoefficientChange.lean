module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.chartDifferentialFixed
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.local_cone_closed_substack_chart_data.cone_translation

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_cotangent_model

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.chartEquiv

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.push.square
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.push.reduce
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.normal_sheaf_chart_transitions

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.coefficient
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.ambient_map_difference_homotopy.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_geometry.conormal_square_commutes
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.conormal_differential_choose_law

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.coefficient.arrow
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.coefficient.api

public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Limits MonoidalCategory Bicategory
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open Pseudofunctor.CoGrothendieck (mapCompIso map)
open scoped Pseudofunctor.StrongTrans MonObj CartesianMonoidalCategory

namespace HodgeAtoms.Stack
namespace CotangentLocal
universe u

attribute [local instance] HasDerivedCategory.standard
attribute [-instance] CategoryTheory.GrothendieckTopology.wEqualsLocallyBijective_type_max

/- The composition cell of represented stacks, written as in the normal-sheaf local model. -/
set_option quotPrecheck false in
local notation "mapComp" =>
  (fun {V W Y : Scheme.{0}} (f : V ⟶ W) (g : W ⟶ Y) =>
    (eqToIso (congrArg (HodgeAtoms.Stack.ofPresheafHom) (yoneda.map_comp f g)) ≪≫
      CategoryTheory.Pseudofunctor.ofPresheafMapComp (yoneda.map f) (yoneda.map g) :
      (show (schemeStack V).toSchPseudofunctor ⟶ (schemeStack Y).toSchPseudofunctor
        from HodgeAtoms.schemeStackMap (f ≫ g)) ≅
        HodgeAtoms.schemeStackMap f ≫ HodgeAtoms.schemeStackMap g))


set_option cleanup.letToHave false in
set_option backward.isDefEq.respectTransparency false in
/-- For one chart change, the conormal arrow map on quotient cohomology sheaves with its two component identities -/
theorem cotangentNormalCoefficientSquareOfLaws {X S : StackInGroupoids.{0}}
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
    ∀ (d : ∀ chart : Chart, M chart ⟶ G chart),
    (∀ chart : Chart, @IsSmoothChartConormalDifferential S hS chart.P chart.U chart.toTarget
      (hP chart) a (locP chart) chart.i chart.isClosedImmersion (Ω chart)
      (omegaModel chart).choose_spec.2.some (d chart)) →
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
  intro schemeMap schemeMapComp Chart hP hr RP locP omegaModel Ω M G d hd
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
      (hd chart) (hd chart')
      cotangentMap (Eq.refl cotangentMap) dΩ ?_ (hM chart) (hM chart') (hGqc chart) (hGqc chart')
    exact hdΩ

theorem qcDifferentialPair_ext {U : Scheme.{0}} {E G H : QuasicoherentSheaf U}
    {d : E ⟶ G} {e : E ⟶ H}
    (h : (⟨G.obj,d.hom⟩ : Σ M : U.Modules, E.obj ⟶ M) = ⟨H.obj,e.hom⟩) :
    (⟨G,d⟩ : Σ M : QuasicoherentSheaf U, E ⟶ M) = ⟨H,e⟩ := by
  rcases G with ⟨G,hG⟩
  rcases H with ⟨H,hH⟩
  rcases d with ⟨d⟩
  rcases e with ⟨e⟩
  change (⟨G,d⟩ : Σ M : U.Modules, E.obj ⟶ M) = ⟨H,e⟩ at h
  cases h
  rfl

set_option cleanup.letToHave false in
set_option backward.isDefEq.respectTransparency false in
theorem chartCoefficientChange {X S : StackInGroupoids.{0}} {p : StackInGroupoids.Hom X S}
    (hS : IsAlgebraicStack S) (a : SmoothAtlas S.toSchPseudofunctor) :
    let Chart := RelativeConeEmbeddingChart p
    let D := fun c : Chart => chartCoefficients hS a c
    let d := fun c : Chart => (D c).choose_spec.choose
    let G := fun c : Chart => (D c).choose
    let E (c : Chart) := @Scheme.Hom.conormal _ _ c.i
      (@IsImmersion.instOfIsClosedImmersion _ _ _ c.isClosedImmersion)
    ∀ (u v : Chart) (k : NormalSheafChartChange p mapComp v u),
    let h := k.ambient.chartMap
    let dM := @conormalSquareMap _ _ _ _ u.i v.i h k.ambient.ambientMap
      u.isClosedImmersion v.isClosedImmersion k.ambient.commutingSquare
    ∃ dG : (Scheme.Modules.pullback h).obj (G u).obj ⟶ (G v).obj,
    IsInducedCotangentTransition hS a u.i v.i h k.ambient.ambientMap u.toTarget v.toTarget
      u.smooth v.smooth k.ambient.overTarget k.ambient.commutingSquare (G u).obj (G v).obj dG ∧
    ∃ onQC : (QuasicoherentSheaf.pullback h).mapArrow.obj (Arrow.mk (d u)) ⟶ Arrow.mk (d v),
    onQC.left.hom = (QuasicoherentSheaf.pullbackCompιIso h).hom.app (E u) ≫ dM ∧
    onQC.right.hom = (QuasicoherentSheaf.pullbackCompιIso h).hom.app (G u) ≫ dG  := by
  intro Chart D d G E
  let point (c : Chart) := chartDifferential_fixed hS a c (G c).obj (d c).hom
    (D c).choose_spec.choose_spec.2
  let d₀ (c : Chart) := (point c).choose
  have law (c : Chart) := (point c).choose_spec.1
  have eq (c : Chart) := (point c).choose_spec.2
  have qc (c : Chart) := Eq.mp
    (congrArg (fun M : c.U.Modules => M.IsQuasicoherent) (congrArg Sigma.fst (eq c))) (G c).property
  have sq := cotangentNormalCoefficientSquareOfLaws hS p a d₀ law
    (fun c => (E c).property) qc
  let L : ∀ c : Chart, Σ H : QuasicoherentSheaf c.U, E c ⟶ H := fun c => ⟨G c,d c⟩
  let K : ∀ c : Chart, Σ H : QuasicoherentSheaf c.U, E c ⟶ H :=
    fun c => ⟨⟨_,qc c⟩, ⟨d₀ c⟩⟩
  have same : L = K := funext fun c => qcDifferentialPair_ext (d := (L c).2)
    (e := (K c).2) (eq c)
  let goal := fun J : ∀ c : Chart, Σ H : QuasicoherentSheaf c.U, E c ⟶ H =>
    ∀ (u v : Chart) (k : NormalSheafChartChange p mapComp v u),
    let h := k.ambient.chartMap
    let dM := @conormalSquareMap _ _ _ _ u.i v.i h k.ambient.ambientMap
      u.isClosedImmersion v.isClosedImmersion k.ambient.commutingSquare
    ∃ dG : (Scheme.Modules.pullback h).obj (J u).1.obj ⟶ (J v).1.obj,
    IsInducedCotangentTransition hS a u.i v.i h k.ambient.ambientMap u.toTarget v.toTarget
      u.smooth v.smooth k.ambient.overTarget k.ambient.commutingSquare (J u).1.obj (J v).1.obj dG ∧
    ∃ onQC : (QuasicoherentSheaf.pullback h).mapArrow.obj (Arrow.mk (J u).2) ⟶ Arrow.mk (J v).2,
    onQC.left.hom = (QuasicoherentSheaf.pullbackCompιIso h).hom.app (E u) ≫ dM ∧
    onQC.right.hom = (QuasicoherentSheaf.pullbackCompιIso h).hom.app (J u).1 ≫ dG
  exact (congrArg goal same).mpr sq

end CotangentLocal
end HodgeAtoms.Stack

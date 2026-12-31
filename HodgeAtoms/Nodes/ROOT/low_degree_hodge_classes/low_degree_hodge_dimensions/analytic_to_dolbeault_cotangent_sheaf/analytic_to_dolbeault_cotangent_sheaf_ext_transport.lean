module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.low_degree_hodge_dimensions.coherent_dolbeault_comparison.scheme_lft_of_over_complex
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.Manifold
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.ProjectiveHausdorff
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.ProjectiveCompact
public import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
public import Oka.AnalyticSpace.CohomologyModule
public import Oka.Analytification.GAGA.SheafAnalytification
public import TauCeti.AlgebraicGeometry.Modules.Differentials.Basic
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.canonical_section.gaga_global_sections.twist_comparison.scalar_sheaf_endomorphism
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.canonical_section.gaga_global_sections.twist_comparison.scalar_sheaf_endomorphism.api
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.dolbeault_cohomology.holomorphic_form_sheaf_public.holomorphicFormSheaf
public import Mathlib.CategoryTheory.FintypeCat

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.canonical_section.canonical_sheaf_analytification
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.canonical_section.holomorphic_form_algebraic.projective_analytification_complex_points_homeomorph
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.canonical_section.holomorphic_form_algebraic.smooth_analytification_modules_on_complex_points.comparison_morphism
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.canonical_section.holomorphic_form_algebraic.smooth_analytification_modules_on_complex_points.stalk_injective
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.canonical_section.holomorphic_form_algebraic.smooth_analytification_modules_on_complex_points.stalk_surjective
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.canonical_section.holomorphic_form_algebraic.smooth_analytification_modules_on_complex_points.evaluation_pullback.api
import Oka.Analytification.GAGA.CohomologyComparisonLinear
import Oka.Geometry.RingedSpace.LocallyRingedSpace.CohomologyModule
import Oka.Topology.Sheaves.Cohomology.ClosedEmbedding
import Oka.Topology.Sheaves.Cohomology.BaseChange
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.low_degree_hodge_dimensions.analytic_to_dolbeault_cotangent_sheaf.complex_point_tau_constant
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.low_degree_hodge_dimensions.analytic_to_dolbeault_cotangent_sheaf.closed_embedding_scalar
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.functorial_line_bundle_analytification.carrier

public section

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open scoped Manifold ContDiff

namespace HodgeAtoms

/-- Ext-level scalar-compatible comparison between cohomology of the Oka analytification of
relative differentials and Ext sheaf cohomology of the holomorphic one-form sheaf. -/
@[blueprint "analytic_to_dolbeault_cotangent_sheaf_ext_transport"]
theorem analyticToDolbeaultCotangentSheaf_extTransport
    (X : Over (Spec (CommRingCat.of ℂ))) [AlgebraicGeometry.IsIntegral X.left] [Smooth X.hom]
    [IsProjective X.hom] (d : ℕ) [SmoothOfRelativeDimension d X.hom]
    [IsManifold 𝓘(ℂ, Fin d → ℂ) ω (ComplexPoint X)]
    (hLFT : LocallyOfFiniteType X.hom) (q : ℕ) :
    letI : SecondCountableTopology (ComplexPoint X) :=
      ChartedSpace.secondCountable_of_sigmaCompact (Fin d → ℂ) (ComplexPoint X)
    let Ω := holomorphicFormSheaf d 1 (ComplexPoint X)
    let F := (SheafOfModules.toSheaf _).obj Ω
    let J := Opens.grothendieckTopology (TopCat.of (ComplexPoint X))
    let A := LocallyRingedSpace.H ((ComplexAnalytic.analytificationModules
      (schemeLFTOfOverComplex X hLFT)).obj (X.left.relativeDifferentials ℂ)) q
    let R := TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin d → ℂ) (ComplexPoint X)
    let R₀ := (sheafCompose _ (forget₂ CommRingCat RingCat)).obj R
    let scalar0 (c : ℂ) : F ⟶ F :=
      scalarSheafEndomorphism (TopCat.of (ComplexPoint X)) R₀ (op ⊤)
        (fun U => (homOfLE (fun _ _ => trivial) : unop U ⟶ ⊤).op)
        (algebraMap ℂ (R.obj.obj (op ⊤))) Ω c
    ∀ (scalar : ℂ → (F ⟶ F)), (∀ c, scalar c = scalar0 c) →
      ∃ e : A ≃+ (Sheaf.functorH J q).obj F,
        ∀ (c : ℂ) (x : A),
          e (c • x) = ((Sheaf.functorH J q).map (scalar c)).hom (e x) := by
  extract_lets Ω F J A R R₀ scalar0
  intro scalar hscalar
  letI : SecondCountableTopology (ComplexPoint X) :=
    ChartedSpace.secondCountable_of_sigmaCompact (Fin d → ℂ) (ComplexPoint X)
  let T := schemeLFTOfOverComplex X hLFT
  let Z := ComplexAnalytic.analytification.obj T
  let π : Z.toLocallyRingedSpace ⟶ X.left.toLocallyRingedSpace :=
    ComplexAnalytic.analytificationπLRS T
  let b := complexPointEvaluationHom X d
  let L := X.left.relativeDifferentials ℂ
  let P := (ComplexAnalytic.analytificationModules T).obj L
  obtain ⟨e, he⟩ := projectiveAnalytificationComplexPointsHomeomorph X hLFT
  let u : Z.toLocallyRingedSpace.toTopCat ⟶ TopCat.of (ComplexPoint X) :=
    (TopCat.isoOfHomeo e).hom
  have hComparison : ∃ i : Z.toLocallyRingedSpace ≅ complexPointLocallyRingedSpace X d,
      i.hom ≫ b = π ∧ i.hom.base = u := by
    obtain ⟨q, hq, hqa⟩ := smoothComplexPointComparisonMorphism X d hLFT e he
    have (z : (complexPointLocallyRingedSpace X d).toSheafedSpace) :
        IsIso (q.stalkMap z) :=
      (ConcreteCategory.isIso_iff_bijective _).2
        ⟨smoothComplexPointComparisonStalkInjective X d hLFT e q hq hqa z,
          smoothComplexPointComparisonStalkSurjective X d hLFT e q hq hqa z⟩
    have : LocallyRingedSpace.IsOpenImmersion q :=
      LocallyRingedSpace.IsOpenImmersion.of_stalk_iso q
        (hq.symm ▸ e.symm.isOpenEmbedding)
    have : Epi q.base := by
      rw [hq]
      infer_instance
    have : IsIso q := LocallyRingedSpace.IsOpenImmersion.to_iso q
    refine ⟨(asIso q).symm, ?_, ?_⟩
    · have hqa' : q ≫ π = b := hqa
      calc
        inv q ≫ b = inv q ≫ q ≫ π := congrArg (inv q ≫ ·) hqa'.symm
        _ = π := IsIso.inv_hom_id_assoc q π
    · have ht : LocallyRingedSpace.forgetToTop.mapIso (asIso q) =
          (TopCat.isoOfHomeo e).symm := Iso.ext hq
      exact congrArg Iso.inv ht
  obtain ⟨i, hi, hbase⟩ := hComparison
  have hPullbackMod : Nonempty
      ((SheafOfModules.pushforward i.hom.toRingSheafHom).obj P ≅
        b.pullbackModules.obj L) := by
    have idPull (Y : LocallyRingedSpace.{0}) :
        (𝟙 Y : Y ⟶ Y).pullbackModules ≅ 𝟭 _ := by
      exact SheafOfModules.pullbackId Y.ringSheaf
    let eqv := CategoryTheory.Equivalence.mk i.hom.pullbackModules i.inv.pullbackModules
      (LocallyRingedSpace.Hom.pullbackModulesComp i.inv i.hom ≪≫
        LocallyRingedSpace.Hom.pullbackModulesCongr i.inv_hom_id ≪≫ idPull _).symm
      (LocallyRingedSpace.Hom.pullbackModulesComp i.hom i.inv ≪≫
        LocallyRingedSpace.Hom.pullbackModulesCongr i.hom_inv_id ≪≫ idPull _)
    have h := i.hom.pullbackModulesAdj.rightAdjointUniq eqv.toAdjunction
    have hcomp : i.inv ≫ π = b := by rw [← hi, Iso.inv_hom_id_assoc]
    have hm := (LocallyRingedSpace.Hom.pullbackModulesComp i.inv π ≪≫
      LocallyRingedSpace.Hom.pullbackModulesCongr hcomp).app L
    exact ⟨h.app (π.pullbackModules.obj L) ≪≫ hm⟩
  obtain ⟨modA⟩ := hPullbackMod
  let KCp := Opens.grothendieckTopology ↑(complexPointLocallyRingedSpace X d).toPresheafedSpace
  let R0 : Sheaf KCp RingCat :=
    (sheafCompose KCp (forget₂ CommRingCat RingCat)).obj
      (TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin d → ℂ) (ComplexPoint X))
  let τ : R0 ≅ (complexPointLocallyRingedSpace X d).ringSheaf :=
    (sheafCompose KCp (forget₂ CommRingCat RingCat)).mapIso
      (holomorphicStructureSheafHironakaIso (E := Fin d → ℂ) (ComplexPoint X))
  let pushTau := SheafOfModules.pushforward.{0} (F := 𝟭 _) (S := R0)
    (R := (complexPointLocallyRingedSpace X d).ringSheaf) τ.hom
  have hEvalMod : Nonempty
      (pushTau.obj (b.pullbackModules.obj L) ≅ analytificationOfModule X d L) := by
    let pushInv := SheafOfModules.pushforward.{0} (F := 𝟭 _)
      (S := (complexPointLocallyRingedSpace X d).ringSheaf) (R := R0) τ.inv
    have hAdj : pushTau ⊣ pushInv := by
      refine SheafOfModules.pushforwardPushforwardAdj (S := R0)
        (R := (complexPointLocallyRingedSpace X d).ringSheaf)
        Adjunction.id τ.hom τ.inv ?_ ?_
      · change 𝟙 _ = τ.inv.hom ≫ τ.hom.hom
        exact congrArg (fun f : (complexPointLocallyRingedSpace X d).ringSheaf ⟶ (complexPointLocallyRingedSpace X d).ringSheaf => f.hom) τ.inv_hom_id.symm
      · rw [Adjunction.id_unit, NatTrans.op_id]
        calc
          _ = τ.hom.hom ≫ τ.inv.hom ≫ 𝟙 R0.obj :=
            congrArg (fun t : R0.obj ⟶ R0.obj => τ.hom.hom ≫ τ.inv.hom ≫ t)
              (Functor.whiskerRight_id' (G := (𝟭 (Opens ↑(complexPointLocallyRingedSpace X d).toPresheafedSpace)).op) R0.obj)
          _ = 𝟙 R0.obj := by
            rw [Category.comp_id]
            exact congrArg (fun f : R0 ⟶ R0 => f.hom) τ.hom_inv_id
    let : pushInv.IsRightAdjoint := hAdj.isRightAdjoint
    let : (PresheafOfModules.pushforward.{0} b.toRingSheafHom.hom).IsRightAdjoint :=
      PresheafOfModules.instIsRightAdjointPushforward _
    let : (SheafOfModules.pushforward.{0} b.toRingSheafHom).IsRightAdjoint :=
      SheafOfModules.instIsRightAdjointPushforward _
    have hComp := (SheafOfModules.pullbackComp.{0} (G := 𝟭 _) (K' := KCp) (R' := R0)
      b.toRingSheafHom τ.inv).app L
    let M := b.pullbackModules.obj L
    have hChange := (Adjunction.leftAdjointUniq
      (SheafOfModules.pullbackPushforwardAdjunction (F := 𝟭 _)
        (S := (complexPointLocallyRingedSpace X d).ringSheaf) (R := R0) τ.inv) hAdj).app M
    rw [(analytificationOfModule_eq_pullback_evaluation_inv X d L).2]
    exact ⟨hChange.symm ≪≫ hComp⟩
  obtain ⟨modB⟩ := hEvalMod
  let modTau : pushTau.obj ((SheafOfModules.pushforward i.hom.toRingSheafHom).obj P) ≅
      analytificationOfModule X d L :=
    pushTau.mapIso modA ≪≫ modB
  have hCompApp : ∀ {C : Type} [Category C] {J' : GrothendieckTopology C}
      {F G H : Sheaf J' AddCommGrpCat.{0}} (f : F ⟶ G) (g : G ⟶ H) (U : Cᵒᵖ)
      (x : F.obj.obj U), ((f ≫ g).hom.app U).hom x =
      (g.hom.app U).hom ((f.hom.app U).hom x) :=
    fun f g U x => rfl
  have hj1 : ∃ k : ((TopCat.Sheaf.pushforward AddCommGrpCat u).obj
        ((SheafOfModules.toSheaf _).obj P)) ≅
      (SheafOfModules.toSheaf _).obj (analytificationOfModule X d L),
      ∀ c : ℂ, (TopCat.Sheaf.pushforwardAb u).map
          ((SheafOfModules.toSheaf _).map (LocallyRingedSpace.modulesSMul P (Z.algebraMap c))) ≫ k.hom =
        k.hom ≫ scalarSheafEndomorphism (TopCat.of (ComplexPoint X)) R0 (op ⊤)
          (fun U => (homOfLE (fun _ _ => trivial) : unop U ⟶ ⊤).op)
          (algebraMap ℂ (R.obj.obj (op ⊤))) (analytificationOfModule X d L) c := by
    rw [← hbase]
    refine ⟨(SheafOfModules.toSheaf _).mapIso modTau, ?_⟩
    intro c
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
    have hΓinv : i.hom.globalSectionsRingHom
        (i.inv.globalSectionsRingHom (Z.algebraMap c)) = Z.algebraMap c := by
      calc i.hom.globalSectionsRingHom (i.inv.globalSectionsRingHom (Z.algebraMap c)) =
            (i.hom ≫ i.inv).globalSectionsRingHom (Z.algebraMap c) :=
          hΓcomp i.hom i.inv _
        _ = Z.algebraMap c := by
          rw [Iso.hom_inv_id]
          simp only [LocallyRingedSpace.Hom.globalSectionsRingHom, Functor.map_id,
            RingCat.id_apply]
          rfl
    have hPi : (SheafOfModules.pushforward i.hom.toRingSheafHom).map
          (LocallyRingedSpace.modulesSMul P (Z.algebraMap c)) =
        LocallyRingedSpace.modulesSMul ((SheafOfModules.pushforward i.hom.toRingSheafHom).obj P)
          (i.inv.globalSectionsRingHom (Z.algebraMap c)) := by
      have h := LocallyRingedSpace.pushforward_map_modulesSMul i.hom P
        (i.inv.globalSectionsRingHom (Z.algebraMap c))
      rwa [hΓinv] at h
    have hPushAb : (TopCat.Sheaf.pushforwardAb i.hom.base).map
          ((SheafOfModules.toSheaf _).map (LocallyRingedSpace.modulesSMul P (Z.algebraMap c))) =
        (SheafOfModules.toSheaf _).map
          (LocallyRingedSpace.modulesSMul ((SheafOfModules.pushforward i.hom.toRingSheafHom).obj P)
            (i.inv.globalSectionsRingHom (Z.algebraMap c))) := by
      rw [← hPi]
      rfl
    have hPush : scalarSheafEndomorphism (TopCat.of (ComplexPoint X)) R0 (op ⊤)
          (fun U => (homOfLE (fun _ _ => trivial) : unop U ⟶ ⊤).op)
          (algebraMap ℂ (R.obj.obj (op ⊤)))
          (pushTau.obj ((SheafOfModules.pushforward i.hom.toRingSheafHom).obj P)) c =
        (SheafOfModules.toSheaf _).map
          (LocallyRingedSpace.modulesSMul ((SheafOfModules.pushforward i.hom.toRingSheafHom).obj P)
            (τ.hom.hom.app (op ⊤) (algebraMap ℂ (R.obj.obj (op ⊤)) c))) := by
      ext U m
      let m' : ((SheafOfModules.pushforward i.hom.toRingSheafHom).obj P).val.obj U := m
      erw [scalarSheafEndomorphism_hom_app_apply]
      exact congrArg (fun a : (complexPointLocallyRingedSpace X d).ringSheaf.obj.obj U => a • m')
        (ConcreteCategory.congr_hom (τ.hom.hom.naturality _) _)
    have hTauMod : (SheafOfModules.toSheaf R0).map modTau.hom ≫
          scalarSheafEndomorphism (TopCat.of (ComplexPoint X)) R0 (op ⊤)
            (fun U => (homOfLE (fun _ _ => trivial) : unop U ⟶ ⊤).op)
            (algebraMap ℂ (R.obj.obj (op ⊤))) (analytificationOfModule X d L) c =
        scalarSheafEndomorphism (TopCat.of (ComplexPoint X)) R0 (op ⊤)
            (fun U => (homOfLE (fun _ _ => trivial) : unop U ⟶ ⊤).op)
            (algebraMap ℂ (R.obj.obj (op ⊤)))
            (pushTau.obj ((SheafOfModules.pushforward i.hom.toRingSheafHom).obj P)) c ≫
          (SheafOfModules.toSheaf R0).map modTau.hom := by
      ext U m
      let m' : (pushTau.obj ((SheafOfModules.pushforward i.hom.toRingSheafHom).obj P)).val.obj U := m
      erw [hCompApp, hCompApp, scalarSheafEndomorphism_hom_app_apply,
        scalarSheafEndomorphism_hom_app_apply]
      exact (map_smul (modTau.hom.val.app U).hom _ m').symm
    have hSc : (TopCat.Sheaf.pushforwardAb i.hom.base).map
          ((SheafOfModules.toSheaf _).map (LocallyRingedSpace.modulesSMul P (Z.algebraMap c))) =
        scalarSheafEndomorphism (TopCat.of (ComplexPoint X)) R0 (op ⊤)
          (fun U => (homOfLE (fun _ _ => trivial) : unop U ⟶ ⊤).op)
          (algebraMap ℂ (R.obj.obj (op ⊤)))
          (pushTau.obj ((SheafOfModules.pushforward i.hom.toRingSheafHom).obj P)) c := by
      have hτc : τ.hom.hom.app (op ⊤) (algebraMap ℂ (R.obj.obj (op ⊤)) c) =
          i.inv.globalSectionsRingHom (Z.algebraMap c) :=
        (complexPointTauConstant X d hLFT i hi c).2.2.2
      rw [hPushAb, hPush, hτc]
    rw [show ((SheafOfModules.toSheaf _).mapIso modTau).hom =
        (SheafOfModules.toSheaf R0).map modTau.hom from rfl]
    exact (congrArg (· ≫ (SheafOfModules.toSheaf R0).map modTau.hom) hSc).trans
      hTauMod.symm
  obtain ⟨hj1, hj1comm⟩ := hj1
  let aTop : TopCat.of (ComplexPoint X) ⟶ X.left.toTopCat :=
    TopCat.ofHom ⟨Point.underlying, ComplexPoint.continuous_underlying_to_zariski X⟩
  letI : (Opens.map aTop).IsContinuous
      (Opens.grothendieckTopology X.left)
      (Opens.grothendieckTopology (TopCat.of (ComplexPoint X))) := by
    apply Functor.isContinuous_of_coverPreserving
    · exact compatiblePreserving_opens_map aTop
    · exact coverPreserving_opens_map aTop
  let φY := pointwiseEvaluationRingSheafMorphism X d aTop rfl
  letI : (PresheafOfModules.pushforward φY.hom).IsRightAdjoint :=
    PresheafOfModules.instIsRightAdjointPushforward _
  letI : (SheafOfModules.pushforward φY).IsRightAdjoint :=
    SheafOfModules.instIsRightAdjointPushforward φY
  have hanExt : analytificationOfModule X d L ≅
      analytificationOfModule X d ((SheafOfModules.exteriorPower X.left.sheaf 1).obj L) := by
    rw [analytificationOfModule_eq_pullback_pointwiseEvaluation X d L aTop rfl,
      analytificationOfModule_eq_pullback_pointwiseEvaluation X d
        ((SheafOfModules.exteriorPower X.left.sheaf 1).obj L) aTop rfl]
    exact (SheafOfModules.pullback (F := Opens.map aTop) φY).mapIso
      ((SheafOfModules.exteriorPowerOneIso X.left.sheaf).app L).symm
  letI : LocallyOfFiniteType X.hom := hLFT
  have hcanonIso : IsIso (canonicalSheafAnalytificationMap X d 1) :=
    (canonicalSheafAnalytification X d 1).1
  letI : IsIso (canonicalSheafAnalytificationMap X d 1) := hcanonIso
  let isoCan := asIso (canonicalSheafAnalytificationMap X d 1)
  let j : ((TopCat.Sheaf.pushforward AddCommGrpCat u).obj
        ((SheafOfModules.toSheaf _).obj P)) ≅
      (SheafOfModules.toSheaf _).obj (holomorphicFormSheaf d 1 (ComplexPoint X)) :=
    hj1 ≪≫ (SheafOfModules.toSheaf _).mapIso (hanExt ≪≫ isoCan)
  have hf : Topology.IsClosedEmbedding (⇑(ConcreteCategory.hom u)) :=
    e.isClosedEmbedding
  let eTotal : A ≃+ (Sheaf.functorH J q).obj F :=
    (TopCat.Sheaf.H.pushforwardClosedEmbeddingAddEquiv hf
      ((SheafOfModules.toSheaf _).obj P) q).trans
      (TopCat.Sheaf.H.addEquivOfIso j q)
  have hTau : ∀ {S : Sheaf J RingCat} {M N : SheafOfModules.{0} S} (ρ : ℂ →+* S.obj.obj (op ⊤)) (φ : M ⟶ N) (c : ℂ),
      (SheafOfModules.toSheaf S).map φ ≫
        scalarSheafEndomorphism (TopCat.of (ComplexPoint X)) S (op ⊤)
          (fun U => (homOfLE (fun _ _ => trivial) : unop U ⟶ ⊤).op)
          ρ N c
      = scalarSheafEndomorphism (TopCat.of (ComplexPoint X)) S (op ⊤)
          (fun U => (homOfLE (fun _ _ => trivial) : unop U ⟶ ⊤).op)
          ρ M c ≫
        (SheafOfModules.toSheaf S).map φ := by
    intro S M N ρ φ c
    ext U m
    let m' : M.val.obj U := m
    erw [hCompApp, hCompApp, scalarSheafEndomorphism_hom_app_apply,
      scalarSheafEndomorphism_hom_app_apply]
    exact (map_smul (φ.val.app U).hom _ m').symm
  have hscSmul : ∀ (c : ℂ) (x : A), c • x =
      TopCat.Sheaf.H.map
        ((SheafOfModules.toSheaf _).map
          (LocallyRingedSpace.modulesSMul P (Z.algebraMap c))) q x := by
    intro c x
    show (Z.algebraMap c) • x = _
    exact LocallyRingedSpace.H.smul_def P (Z.algebraMap c) x
  have hjcomm : ∀ c : ℂ, (TopCat.Sheaf.pushforwardAb u).map
        ((SheafOfModules.toSheaf _).map
          (LocallyRingedSpace.modulesSMul P (Z.algebraMap c))) ≫ j.hom =
      j.hom ≫ scalar c := by
    intro c
    have hstep2 : scalarSheafEndomorphism (TopCat.of (ComplexPoint X))
          ((sheafCompose (Opens.grothendieckTopology (TopCat.of (ComplexPoint X)))
            (forget₂ CommRingCat RingCat)).obj
            (TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin d → ℂ) (ComplexPoint X)))
          (op ⊤)
          (fun U => (homOfLE (fun _ _ => trivial) : unop U ⟶ ⊤).op)
          (algebraMap ℂ (R.obj.obj (op ⊤))) (analytificationOfModule X d L) c ≫
          ((SheafOfModules.toSheaf _).mapIso (hanExt ≪≫ isoCan)).hom =
        ((SheafOfModules.toSheaf _).mapIso (hanExt ≪≫ isoCan)).hom ≫ scalar c := by
      simp only [Functor.mapIso_hom, Iso.trans_hom, Functor.map_comp]
      rw [← Category.assoc, ← hTau (algebraMap ℂ (R.obj.obj (op ⊤))) hanExt.hom c,
        Category.assoc, ← hTau (algebraMap ℂ (R.obj.obj (op ⊤))) isoCan.hom c,
        ← Category.assoc, hscalar c]
    have hScR : scalarSheafEndomorphism (TopCat.of (ComplexPoint X)) R0 (op ⊤)
          (fun U => (homOfLE (fun _ _ => trivial) : unop U ⟶ ⊤).op)
          (algebraMap ℂ (R.obj.obj (op ⊤))) (analytificationOfModule X d L) c =
        scalarSheafEndomorphism (TopCat.of (ComplexPoint X))
          ((sheafCompose (Opens.grothendieckTopology (TopCat.of (ComplexPoint X)))
            (forget₂ CommRingCat RingCat)).obj
            (TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin d → ℂ) (ComplexPoint X)))
          (op ⊤)
          (fun U => (homOfLE (fun _ _ => trivial) : unop U ⟶ ⊤).op)
          (algebraMap ℂ (R.obj.obj (op ⊤))) (analytificationOfModule X d L) c := rfl
    calc (TopCat.Sheaf.pushforwardAb u).map
            ((SheafOfModules.toSheaf _).map
              (LocallyRingedSpace.modulesSMul P (Z.algebraMap c))) ≫ j.hom =
          ((TopCat.Sheaf.pushforwardAb u).map
              ((SheafOfModules.toSheaf _).map
                (LocallyRingedSpace.modulesSMul P (Z.algebraMap c))) ≫ hj1.hom) ≫
            ((SheafOfModules.toSheaf _).mapIso (hanExt ≪≫ isoCan)).hom := by
          show (TopCat.Sheaf.pushforwardAb u).map
                ((SheafOfModules.toSheaf _).map
                  (LocallyRingedSpace.modulesSMul P (Z.algebraMap c))) ≫
                (hj1.hom ≫ ((SheafOfModules.toSheaf _).mapIso (hanExt ≪≫ isoCan)).hom) =
              ((TopCat.Sheaf.pushforwardAb u).map
                ((SheafOfModules.toSheaf _).map
                  (LocallyRingedSpace.modulesSMul P (Z.algebraMap c))) ≫ hj1.hom) ≫
              ((SheafOfModules.toSheaf _).mapIso (hanExt ≪≫ isoCan)).hom
          exact (Category.assoc _ _ _).symm
      _ = (hj1.hom ≫ scalarSheafEndomorphism (TopCat.of (ComplexPoint X)) R0 (op ⊤)
              (fun U => (homOfLE (fun _ _ => trivial) : unop U ⟶ ⊤).op)
              (algebraMap ℂ (R.obj.obj (op ⊤))) (analytificationOfModule X d L) c) ≫
            ((SheafOfModules.toSheaf _).mapIso (hanExt ≪≫ isoCan)).hom :=
          congrArg (· ≫ ((SheafOfModules.toSheaf _).mapIso (hanExt ≪≫ isoCan)).hom)
            (hj1comm c)
      _ = hj1.hom ≫ (scalarSheafEndomorphism (TopCat.of (ComplexPoint X)) R0 (op ⊤)
              (fun U => (homOfLE (fun _ _ => trivial) : unop U ⟶ ⊤).op)
              (algebraMap ℂ (R.obj.obj (op ⊤))) (analytificationOfModule X d L) c ≫
            ((SheafOfModules.toSheaf _).mapIso (hanExt ≪≫ isoCan)).hom) :=
          Category.assoc _ _ _
      _ = hj1.hom ≫ (scalarSheafEndomorphism (TopCat.of (ComplexPoint X))
              ((sheafCompose (Opens.grothendieckTopology (TopCat.of (ComplexPoint X)))
                (forget₂ CommRingCat RingCat)).obj
                (TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin d → ℂ) (ComplexPoint X)))
              (op ⊤)
              (fun U => (homOfLE (fun _ _ => trivial) : unop U ⟶ ⊤).op)
              (algebraMap ℂ (R.obj.obj (op ⊤))) (analytificationOfModule X d L) c ≫
            ((SheafOfModules.toSheaf _).mapIso (hanExt ≪≫ isoCan)).hom) :=
          congrArg (hj1.hom ≫ ·)
            (congrArg (· ≫ ((SheafOfModules.toSheaf _).mapIso (hanExt ≪≫ isoCan)).hom) hScR)
      _ = hj1.hom ≫ (((SheafOfModules.toSheaf _).mapIso (hanExt ≪≫ isoCan)).hom ≫
            scalar c) :=
          congrArg (hj1.hom ≫ ·) hstep2
      _ = j.hom ≫ scalar c := by
          show hj1.hom ≫ (((SheafOfModules.toSheaf _).mapIso (hanExt ≪≫ isoCan)).hom ≫
                scalar c) =
              (hj1.hom ≫ ((SheafOfModules.toSheaf _).mapIso (hanExt ≪≫ isoCan)).hom) ≫
                scalar c
          exact (Category.assoc _ _ _).symm
  refine ⟨eTotal, ?_⟩
  intro c x
  rw [hscSmul c x]
  exact closedEmbeddingAddEquiv_intertwine hf j (hjcomm c) q x

end HodgeAtoms
